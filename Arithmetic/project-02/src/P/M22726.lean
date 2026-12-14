module
public import P.M10191
public import P.M54019

@[expose] public section

namespace w387988.w430892

def w064250 : Prop := w883088 → ∀ A B, w089930 A B →
  w960351 (fun g => 3 * A (w738265 g)) fun g d => B (w738265 g) d + A (w738265 g) * w738265 g * d

def w056450 : Prop := ∀ A B, w960351 A B →
  w060746 (fun g => A (w738265 g) * w738265 g ^ 4)
    fun g d => B (w738265 g) d + A (w738265 g) * w738265 g ^ 5 * d

end w387988.w430892
