(declare-const x Int)
(assert (or (<= x 0) (>= x 10)))
(assert (and (> x 0) (< x 10)))
(check-sat)
