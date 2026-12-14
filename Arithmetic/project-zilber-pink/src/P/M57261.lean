import P.M73639
import P.M86607
import P.M89441
import P.M08977
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w443636
open Matrix w380013 w380013.K w380013.A w380013.w559729 w063846
open w933418 (w940399 v159054 v083616)
theorem w188990 (w644784 : w460388) (w410163 : w842124) (w430807 : w703814) (el : w760503) (eps : w015664) (w213413 : w181655) (w435575 : w500482) (nb : w976151) (span : w544598) (inc : w204675)
    (w185933 : w015778) (w444312 : w387321) (w848565 : w782289) (w874362 : w476069.w334230) (w255345 : w205585) (w292208 : w824948) : w197801 := w581521.w380013.w786381.up (
  w400162 (w575629 (w901604 inc)) <| w400162 (w575629 w185933) <| w400162 w444312 <| w400162 w848565 <| w400162 (w422338 ⟨w644784, w410163, w430807, el, eps, w213413, w435575, nb, span⟩) <|
    w844077 fun D _ p _ e _ h3 _ κ _ w848565 _ w444312 _ w185933 _ inc k E₀ r M w335936 a ha U φ I w384715 n g m f v => by
  obtain ⟨c1, c2, -⟩ := w444312 k E₀ r
  have hs : ∀ g ∈ w619142 e.H e.μ e.w836620, g ∈ w357067 e k E₀ := fun g m => by
    rcases k.eq_zero_or_pos with rfl | w450000
    · exact c2 g m (.inl fun _ _ => by simp)
    exact (w185933 k ⟨⟨w357067 e k E₀, fun a b => c1 _ a _ b⟩, c2 1 ⟨one_mem _, map_one e.w836620.mapMatrix⟩ (.inr (one_mem _))⟩ (fun _ h => h.1) c2
      (w848565 k E₀ w450000 r)).ge m
  let J : w716763 e k := ⟨M, w335936, a, ha, U, φ, I, w384715, n⟩
  refine κ.w059429 r J f fun z s ⟨α, E, al, on⟩ => ?_
  obtain ⟨ε, u, a1, a2, G, b, d1, d2⟩ := κ.w022064 r (w385556 al) on
  have P := κ.v204373.2.1
  have i : w060560 e.H ε := inc _ ε (by
    have := P.2
    exact IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)) a1 ℂ (e.w.V.subtype.comp e.ι) (by
    have γ : w476069.w161820 e.H ℂ := e.hH.1.w113447 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
    obtain ⟨F, t, ht, f, rfl⟩ := r.1
    obtain ⟨⟨j, h⟩, q, -⟩ := al
    obtain ⟨g₁, m₁, e₁⟩ := B.w391851 w292208 e (B.w014646.1 (B.w995030 h3 w874362 w255345 (w803180 h) (q := ⟨⟨3, Nat.prime_three⟩, h3.ne⟩) (j := 1)
      one_lt_two fun i j => by
        rw [pow_one, ← w410623]
        exact w480588 e.w672876.1 q i j ⟨⟨3, Nat.prime_three⟩, fun c => e.w080042 (Eq.dvd (Eq.symm c))⟩)) on
    obtain ⟨g₀, m₀, e₀⟩ := f.w857745 _ a ha _ _ E on
    obtain ⟨h₀, n₀, -, f₀⟩ := γ.w086024 m₀
    obtain ⟨h₁, n₁, f₁, -⟩ := γ.w086024 m₁
    have : w364621 e ε * g₁ = t * h₀ := w458016 on (by
      rw [Matrix.mul_assoc, ← e₁, ← Matrix.mul_assoc, u, e₀, Matrix.mul_assoc, ← Matrix.mul_assoc h₀, f₀, Matrix.one_mul])
    change w364621 e ε ∈ _
    rw [← mul_one (w364621 e ε), ← f₁, ← mul_assoc, this]
    exact mul_mem (mul_mem (w476069.w202949 ht) n₀) n₁)
  obtain ⟨V, I', π, t, -⟩ := κ.w560527 J
  obtain ⟨y, ⟨w223984, y2⟩, -⟩ := t.un _ _ z G _ _ P κ.w384715 b i a2 w621459 d1
  obtain ⟨x, ⟨x1, w838305⟩, -⟩ := t.un _ _ z G _ _ P κ.w384715 b (w305617 I.fr.1 z) (w384863 I.fr.2.1 z) (w414433 z I.ok.2.2) d2
  obtain ⟨g', m', c⟩ := t.tr _ y x P κ.v204373.2.2.1.isPrime (w223984.trans x1.symm)
  rw [← t.hm.1.w403562, w223984, show z.comp J.U.j = _ from s] at c
  refine κ.v233583 (J := J) r m (hs _ (w110250 (w766002 κ.w113447 m) m')) ⟨s, α, E, ε, w385556 al, on, u, ?_⟩ f v
  rw [mul_nonsing_inv_cancel_left _ _ (w433939 (w236193 κ.w113447 m))]
  exact w861308 (w839970 w838305) (w861308 c (w914631 g' y2)))
end w581521.w556393.w443636
