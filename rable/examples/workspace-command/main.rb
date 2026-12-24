// Single-byte workspace-admission protocol.
// P (ping) -> P; W (reserve 1 MiB) -> Y on success or N on denial.
// Any other byte -> ? (unknown command). EOF/read failure emit nothing.
// Return statuses are represented in the contract below.
#[verified]
fn main() -> u8 effects [Alloc, Io]
    ensures { result == 0 || result == 1 || result == 2 ||
              result == 3 || result == 4 || result == 5 }
{
    let mut command: u8 = 0;
    let status: u8 = io_read_byte(&mut command);
    let received: bool = status == 0;
    if received {
        let mut reply: u8 = 63;
        let mut outcome: u8 = 4;
        let mut workspace: Vec<u8> = vec_empty::<u8>();
        let ping: bool = command == 80;
        let request: bool = command == 87;
        if ping {
            reply = 80;
            outcome = 0;
        }
        if request {
            // Reserve the entire admitted workspace before publishing a
            // two-byte acknowledgement record. Failure is observable and
            // does not modify existing initialized storage.
            reply = 78;
            outcome = 5;
            let reserved: bool = vec_try_reserve(&mut workspace, 1048576);
            if reserved {
                // An internal record mismatch is not an allowed normal
                // result. Finite proof must exclude this sentinel.
                outcome = 6;
                let tag: bool = vec_try_push(&mut workspace, command);
                if tag {
                    let stored: bool = vec_try_push(&mut workspace, 89);
                    if stored {
                        // Only the initialized payload is read. Capacity
                        // alone would not justify an index.
                        let echoed: u8 = vec_at(&workspace, 0);
                        let same_tag: bool = echoed == 87;
                        if same_tag {
                            reply = vec_at(&workspace, 1);
                            let expected: bool = reply == 89;
                            if expected { outcome = 0; }
                        }
                    }
                }
            }
        }
        vec_drop(workspace);
        let sent: bool = io_write_byte(reply);
        if sent { return outcome; }
        return 3;
    }
    return status;
}
