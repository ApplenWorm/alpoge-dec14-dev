import Mathlib

namespace w439130.w208215.w889322
variable {R : Type} [CommRing R] {a c b d A B x y : R}

theorem w411356 (ha : a ^ 2 = A + x * c * d) (hc : c ^ 2 = B + y * a * b) :
    a * c ^ 9 = (b * d * x * y * (2 * A ^ 2 * b ^ 4 * y ^ 4 + 14 * A * B ^ 2 * b ^ 2 * y ^ 2 + 4 * B ^ 4 + B * b ^ 4 * d ^ 2 * x ^ 2 * y ^ 4)) + (b ^ 2 * d * x * y ^ 2 * (10 * A * B * b ^ 2 * y ^ 2 + 10 * B ^ 3 + b ^ 4 * d ^ 2 * x ^ 2 * y ^ 4)) * a + (b * y * (4 * A ^ 2 * B * b ^ 2 * y ^ 2 + 4 * A * B ^ 3 + 3 * A * b ^ 4 * d ^ 2 * x ^ 2 * y ^ 4 + 10 * B ^ 2 * b ^ 2 * d ^ 2 * x ^ 2 * y ^ 2)) * c + (A ^ 2 * b ^ 4 * y ^ 4 + 6 * A * B ^ 2 * b ^ 2 * y ^ 2 + B ^ 4 + 5 * B * b ^ 4 * d ^ 2 * x ^ 2 * y ^ 4) * a * c := by
  linear_combination (3 * A * B * b ^ 3 * c * y ^ 3 + 2 * A * b ^ 5 * d * x * y ^ 5 + A * b ^ 3 * c ^ 3 * y ^ 3 + B ^ 3 * b * c * y + 6 * B ^ 2 * b ^ 3 * d * x * y ^ 3 + B ^ 2 * b * c ^ 3 * y + 3 * B * b ^ 3 * c ^ 2 * d * x * y ^ 3 + B * b * c ^ 5 * y + b ^ 5 * c * d ^ 2 * x ^ 2 * y ^ 5 + b ^ 3 * c ^ 4 * d * x * y ^ 3 + b * c ^ 7 * y) * ha + (A ^ 2 * b ^ 3 * c * y ^ 3 + 3 * A * B ^ 2 * b * c * y + 3 * A * B * a * b ^ 2 * c * y ^ 2 + 8 * A * B * b ^ 3 * d * x * y ^ 3 + 2 * A * B * b * c ^ 3 * y + 2 * A * a * b ^ 4 * d * x * y ^ 4 + A * a * b ^ 2 * c ^ 3 * y ^ 2 + 2 * A * b ^ 3 * c ^ 2 * d * x * y ^ 3 + A * b * c ^ 5 * y + B ^ 3 * a * c + 4 * B ^ 3 * b * d * x * y + 6 * B ^ 2 * a * b ^ 2 * d * x * y ^ 2 + B ^ 2 * a * c ^ 3 + 3 * B ^ 2 * b * c ^ 2 * d * x * y + 3 * B * a * b ^ 2 * c ^ 2 * d * x * y ^ 2 + B * a * c ^ 5 + 4 * B * b ^ 3 * c * d ^ 2 * x ^ 2 * y ^ 3 + 2 * B * b * c ^ 4 * d * x * y + a * b ^ 4 * c * d ^ 2 * x ^ 2 * y ^ 4 + a * b ^ 2 * c ^ 4 * d * x * y ^ 2 + a * c ^ 7 + b ^ 5 * d ^ 3 * x ^ 3 * y ^ 5 + b ^ 3 * c ^ 3 * d ^ 2 * x ^ 2 * y ^ 3 + b * c ^ 6 * d * x * y) * hc

theorem w121536 (ha : a ^ 2 = A + x * c * d) (hc : c ^ 2 = B + y * a * b) :
    a ^ 9 * c = (b * d * x * y * (4 * A ^ 4 + 14 * A ^ 2 * B * d ^ 2 * x ^ 2 + A * b ^ 2 * d ^ 4 * x ^ 4 * y ^ 2 + 2 * B ^ 2 * d ^ 4 * x ^ 4)) + (d * x * (4 * A ^ 3 * B + 10 * A ^ 2 * b ^ 2 * d ^ 2 * x ^ 2 * y ^ 2 + 4 * A * B ^ 2 * d ^ 2 * x ^ 2 + 3 * B * b ^ 2 * d ^ 4 * x ^ 4 * y ^ 2)) * a + (b * d ^ 2 * x ^ 2 * y * (10 * A ^ 3 + 10 * A * B * d ^ 2 * x ^ 2 + b ^ 2 * d ^ 4 * x ^ 4 * y ^ 2)) * c + (A ^ 4 + 6 * A ^ 2 * B * d ^ 2 * x ^ 2 + 5 * A * b ^ 2 * d ^ 4 * x ^ 4 * y ^ 2 + B ^ 2 * d ^ 4 * x ^ 4) * a * c := by
  linear_combination (A ^ 3 * a * c + 4 * A ^ 3 * b * d * x * y + A ^ 2 * a ^ 3 * c + 3 * A ^ 2 * a * c ^ 2 * d * x + 6 * A ^ 2 * b * c * d ^ 2 * x ^ 2 * y + 3 * A * B * a * c * d ^ 2 * x ^ 2 + 4 * A * B * b * d ^ 3 * x ^ 3 * y + A * a ^ 5 * c + 2 * A * a ^ 3 * c ^ 2 * d * x + 3 * A * a ^ 2 * b * c * d ^ 2 * x ^ 2 * y + 4 * A * b * c ^ 2 * d ^ 3 * x ^ 3 * y + B * a ^ 3 * c * d ^ 2 * x ^ 2 + B * a * c ^ 2 * d ^ 3 * x ^ 3 + 2 * B * b * c * d ^ 4 * x ^ 4 * y + a ^ 7 * c + a ^ 5 * c ^ 2 * d * x + a ^ 4 * b * c * d ^ 2 * x ^ 2 * y + a ^ 2 * b * c ^ 2 * d ^ 3 * x ^ 3 * y + a * b ^ 2 * c * d ^ 4 * x ^ 4 * y ^ 2 + b ^ 3 * d ^ 5 * x ^ 5 * y ^ 3) * ha + (4 * A ^ 3 * a * d * x + 3 * A ^ 2 * a * c * d ^ 2 * x ^ 2 + 10 * A ^ 2 * b * d ^ 3 * x ^ 3 * y + 4 * A * B * a * d ^ 3 * x ^ 3 + 2 * A * a ^ 3 * c * d ^ 2 * x ^ 2 + 4 * A * b * c * d ^ 4 * x ^ 4 * y + B * a * c * d ^ 4 * x ^ 4 + 2 * B * b * d ^ 5 * x ^ 5 * y + a ^ 5 * c * d ^ 2 * x ^ 2 + a ^ 2 * b * c * d ^ 4 * x ^ 4 * y + a * b ^ 2 * d ^ 5 * x ^ 5 * y ^ 2) * hc

theorem w744255 (ha : a ^ 2 = A + x * c * d) (hc : c ^ 2 = B + y * a * b) :
    a ^ 5 * c = (b * d * x * y * (2 * A ^ 2 + B * d ^ 2 * x ^ 2)) + (d * x * (2 * A * B + b ^ 2 * d ^ 2 * x ^ 2 * y ^ 2)) * a + (3 * A * b * d ^ 2 * x ^ 2 * y) * c + (A ^ 2 + B * d ^ 2 * x ^ 2) * a * c := by
  linear_combination (A * a * c + 2 * A * b * d * x * y + a ^ 3 * c + a * c ^ 2 * d * x + b * c * d ^ 2 * x ^ 2 * y) * ha + (2 * A * a * d * x + a * c * d ^ 2 * x ^ 2 + b * d ^ 3 * x ^ 3 * y) * hc

theorem w057986 (ha : a ^ 2 = A + x * c * d) (hc : c ^ 2 = B + y * a * b) :
    a * c ^ 5 = (b * d * x * y * (A * b ^ 2 * y ^ 2 + 2 * B ^ 2)) + (3 * B * b ^ 2 * d * x * y ^ 2) * a + (b * y * (2 * A * B + b ^ 2 * d ^ 2 * x ^ 2 * y ^ 2)) * c + (A * b ^ 2 * y ^ 2 + B ^ 2) * a * c := by
  linear_combination (B * b * c * y + b ^ 3 * d * x * y ^ 3 + b * c ^ 3 * y) * ha + (A * b * c * y + B * a * c + 2 * B * b * d * x * y + a * b ^ 2 * d * x * y ^ 2 + a * c ^ 3 + b * c ^ 2 * d * x * y) * hc

theorem w527469 (ha : a ^ 2 = A + x * c * d) (hc : c ^ 2 = B + y * a * b) :
    a ^ 8 = (A ^ 4 + 6 * A ^ 2 * B * d ^ 2 * x ^ 2 + A * b ^ 2 * d ^ 4 * x ^ 4 * y ^ 2 + B ^ 2 * d ^ 4 * x ^ 4) + (2 * b * d ^ 2 * x ^ 2 * y * (3 * A ^ 2 + B * d ^ 2 * x ^ 2)) * a + (d * x * (4 * A ^ 3 + 4 * A * B * d ^ 2 * x ^ 2 + b ^ 2 * d ^ 4 * x ^ 4 * y ^ 2)) * c + (4 * A * b * d ^ 3 * x ^ 3 * y) * a * c := by
  linear_combination (A ^ 3 + A ^ 2 * a ^ 2 + 3 * A ^ 2 * c * d * x + 3 * A * B * d ^ 2 * x ^ 2 + A * a ^ 4 + 2 * A * a ^ 2 * c * d * x + 3 * A * a * b * d ^ 2 * x ^ 2 * y + B * a ^ 2 * d ^ 2 * x ^ 2 + B * c * d ^ 3 * x ^ 3 + a ^ 6 + a ^ 4 * c * d * x + a ^ 3 * b * d ^ 2 * x ^ 2 * y + a * b * c * d ^ 3 * x ^ 3 * y + b ^ 2 * d ^ 4 * x ^ 4 * y ^ 2) * ha + (3 * A ^ 2 * d ^ 2 * x ^ 2 + 2 * A * a ^ 2 * d ^ 2 * x ^ 2 + B * d ^ 4 * x ^ 4 + a ^ 4 * d ^ 2 * x ^ 2 + a * b * d ^ 4 * x ^ 4 * y) * hc

theorem w744204 (ha : a ^ 2 = A + x * c * d) (hc : c ^ 2 = B + y * a * b) :
    c ^ 8 = (A ^ 2 * b ^ 4 * y ^ 4 + 6 * A * B ^ 2 * b ^ 2 * y ^ 2 + B ^ 4 + B * b ^ 4 * d ^ 2 * x ^ 2 * y ^ 4) + (b * y * (4 * A * B * b ^ 2 * y ^ 2 + 4 * B ^ 3 + b ^ 4 * d ^ 2 * x ^ 2 * y ^ 4)) * a + (2 * b ^ 2 * d * x * y ^ 2 * (A * b ^ 2 * y ^ 2 + 3 * B ^ 2)) * c + (4 * B * b ^ 3 * d * x * y ^ 3) * a * c := by
  linear_combination (A * b ^ 4 * y ^ 4 + 3 * B ^ 2 * b ^ 2 * y ^ 2 + 2 * B * b ^ 2 * c ^ 2 * y ^ 2 + b ^ 4 * c * d * x * y ^ 4 + b ^ 2 * c ^ 4 * y ^ 2) * ha + (3 * A * B * b ^ 2 * y ^ 2 + A * a * b ^ 3 * y ^ 3 + A * b ^ 2 * c ^ 2 * y ^ 2 + B ^ 3 + 3 * B ^ 2 * a * b * y + B ^ 2 * c ^ 2 + 2 * B * a * b * c ^ 2 * y + 3 * B * b ^ 2 * c * d * x * y ^ 2 + B * c ^ 4 + a * b ^ 3 * c * d * x * y ^ 3 + a * b * c ^ 4 * y + b ^ 4 * d ^ 2 * x ^ 2 * y ^ 4 + b ^ 2 * c ^ 3 * d * x * y ^ 2 + c ^ 6) * hc

theorem w374518 (ha : a ^ 2 = A + x * c * d) (hc : c ^ 2 = B + y * a * b) :
    b ^ 4 * (a ^ 5 * c) - d ^ 4 * (a * c ^ 5) = (b ^ 4 * (b * d * x * y * (2 * A ^ 2 + B * d ^ 2 * x ^ 2)) - d ^ 4 * (b * d * x * y * (A * b ^ 2 * y ^ 2 + 2 * B ^ 2))) +
      (b ^ 4 * (d * x * (2 * A * B + b ^ 2 * d ^ 2 * x ^ 2 * y ^ 2)) - d ^ 4 * (3 * B * b ^ 2 * d * x * y ^ 2)) * a +
      (b ^ 4 * (3 * A * b * d ^ 2 * x ^ 2 * y) - d ^ 4 * (b * y * (2 * A * B + b ^ 2 * d ^ 2 * x ^ 2 * y ^ 2))) * c +
      (b ^ 4 * (A ^ 2 + B * d ^ 2 * x ^ 2) - d ^ 4 * (A * b ^ 2 * y ^ 2 + B ^ 2)) * a * c := by
  rw [w744255 ha hc, w057986 ha hc]; ring

end w439130.w208215.w889322
