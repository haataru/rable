# Intermediate stream state widths

These are ordinary pure root fixtures for private compiled/decoded tests at
state widths three through seven. Each imports the *actual* shared helper
`rable/examples/stream-report/support.rb` through the raw module loader in
`private_stream_width_cases.rs`. Width two uses the public-facing example
source itself. No helper is copied or implemented inside the compiler.

The tested source reports the active raw byte prefix and stops on a complete
line `X`. The states alternate literal signed minima/maxima, unsigned maximum
or zero and Boolean lanes after each committed report. Each test checks the
real source observation independently before comparing the compiled closed
candidate; the emitted private frame is not inferred from expected state
words. A later write failure in these fixtures is modeled only.
