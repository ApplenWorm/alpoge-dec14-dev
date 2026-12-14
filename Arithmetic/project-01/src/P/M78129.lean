import P.M13304
import P.M30598

set_option autoImplicit false
noncomputable section
namespace w957154.W
open MvPolynomial w955610 w848704

def w460411 (H : w954675) : Prop := ∀ (W : w689164) (K : W.F), H W K → ∃ (M b : ℕ) (θ : w201436 ℂ M (W.d ^ b)) (B : Set (Fin (M + 1) → ℂ)) (U : v178736 θ B)
  (c : Fin (M + 1) → W.Ω) (a : W.Ω), 0 < b ∧ A.Std U ∧ A.w534253 U ∧ v510590 (v343061 c) = K ∧ ((W.s ^ b) ∘ c = a • fun i => aeval c (θ.F i)) ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin (M + 1)) ℂ), P.IsHomogeneous e → (aeval c P = 0 ↔ ∀ x ∈ B, eval x P = 0)
def v605318 (A : A.w574571) : w384056 := fun _ _ x => A.h x
def w456900 (H : w954675) : Prop := ∀ (W : w689164) (T : W.F) (τ : ℂ ≃+* ℂ), w949109 T → ∃ (W' : w689164) (e : W'.Ω →+* W.Ω), W'.d ∈ Submonoid.powers W.d ∧ Set.range e = T ∧
  (∀ c, e (algebraMap ℂ _ (τ c)) = algebraMap ℂ _ c) ∧ ∀ (K K₁ : W.F) (K' K₁' : W'.F), e '' K' = K → e '' K₁' = K₁ →
    (w949109 K ↔ w949109 K') ∧ w627172 K = w627172 K' ∧ (H W K ↔ H W' K') ∧ (w949109 K₁ → (w069822 K K₁ ↔ w069822 K' K₁') ∧ (w141995 K K₁ ↔ w141995 K' K₁')) ∧ ∀ O, v527894 O →
      v527894 (W := W') (O.comap e) ∧ (w949109 K → ∀ j, w806956 O K j ↔ w806956 (O.comap e) K' j) ∧ ∀ A A' : w957154.A.w574571, (∀ n (x : Fin n → ℂ), A'.h (τ ∘ x) = A.h x) →
        v721114 (v605318 A) O → v721114 (W := W') (v605318 A') (O.comap e)
def w681952 (H : w954675) : Prop := (∀ A n, w181230 H (v605318 A) n) → w906487 H → w460411 H → A.w747705

theorem top (H : w954675) (w502884 : w836032) (w426023 : w906487 H) (w731930 : w295655 H) (g : w993993 H) (w955566 : ∀ A, w879315 (v605318 A)) (w709898 : ∀ A, w455145 H (v605318 A))
    (w592866 : ∀ A, w001552 H (v605318 A)) (w086941 : v896959) (e : w565871) (w609940 : w854589) (w042391 : w259598) (w136255 : w649498) (u : w460411 H) (w785716 : w681952 H)
    (w508400 : A.w140175) (hh : A.v549765) (w321856 : A.w511348) (t : A.w424917) : w828744 ∧ w691679 :=
  t w508400 hh (w785716 (fun A => v044035 H _ w502884 w426023 w731930 g (v791119 (w592866 A) w086941 e w609940 w042391 w136255) (w955566 A) (w709898 A)) w426023 u) w321856

end w957154.W
