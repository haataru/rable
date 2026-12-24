/* Private Linux x86-64 SysV ABI. Not available to Rable source programs. */
#ifndef RABLE_LINUX_BUFFER_H
#define RABLE_LINUX_BUFFER_H

enum {
    RB_LIMIT = -1,
    RB_BAD_HANDLE = -2,
    RB_SHRINK = -3,
    RB_FULL = -4,
    RB_UNINITIALIZED = -5,
    RB_BYTE_RANGE = -6,
    RB_ALLOCATION = -7,
    RB_RELEASE = -8
};

enum {
    RB_CAPACITY_MAX = 1024 * 1024,
    RB_LIVE_MAX = 16
};

/* Success: positive token for new, byte for read, length/capacity for
 * queries, zero for all other operations. Negative values are errors. */
long rable_buffer_new(unsigned long capacity);
long rable_buffer_grow(unsigned long handle, unsigned long capacity);
long rable_buffer_push(unsigned long handle, unsigned long byte);
long rable_buffer_read(unsigned long handle, unsigned long index);
long rable_buffer_write(unsigned long handle, unsigned long index, unsigned long byte);
long rable_buffer_len(unsigned long handle);
long rable_buffer_cap(unsigned long handle);
long rable_buffer_release(unsigned long handle);
#endif
