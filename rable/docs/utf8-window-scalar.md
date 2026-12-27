# Streaming UTF-8 scalar window

The pure standard-library module [text/utf8_window](../library/text/utf8_window.rb) exposes two bounded operations on Copy inputs: `utf8_window_boundary([u8;4], used)` and `utf8_window_decode([u8;4], used)`. They do not allocate, borrow a String, perform I/O, or retain an iterator cursor. The latter calls the former for all framing and canonical UTF-8 validity; it decodes the payload of a complete first scalar only.

`Utf8Scalar { width:u64, status:u8, value:u64 }` preserves the framing fields:

- status 0: a complete first scalar, width 1–4, exact Unicode scalar value (at most U+10FFFF and excluding U+D800..U+DFFF);
- status 1: a valid incomplete prefix, width is the complete scalar width that is still needed, value 0;
- status 2: empty active window, width/value 0; a stream caller determines whether empty means EOF;
- status 3: malformed prefix, width/value 0;
- status 4: active extent larger than 4, width/value 0.

A valid U+0000 has status 0 and width 1, so it is distinct from incomplete, empty, and error states even though its value is also zero. Bytes outside the active extent, and later bytes after the first complete scalar, do not influence it. No Unicode normalization, grapheme segmentation or general owned String iteration is claimed.

The decoder's contracts preserve the existing width/status specification and prove exact payload arithmetic and canonical scalar bounds. The shared independent oracle uses the standard Rust character decoder and a prefix set from the standard scalar encoder, not copied Rable predicates. Pure MIR checks cover the previous exact 48-case window corpus, all possible single active bytes, exhaustive second bytes around lead boundaries, Unicode edges/incomplete prefixes, and corrupted continuations. Additional fixed machine-model checks decode packed, recoverable status/width/value cells without launching generated images.