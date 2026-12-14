import P.M91941

set_option autoImplicit false
namespace w803620
open GT

def w978068 : Prop := ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], (⊤ : IntermediateField k K).FG →
  {W : IntermediateField k K | w909576 k W}.Finite
def v006515 : Prop := ∀ (k K W : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K] [Field W] [Algebra k W],
  (⊤ : IntermediateField k K).FG → w909576 k W → Finite (W →ₐ[k] K)

end w803620
