import P.M63426
import P.M81079
set_option autoImplicit false
noncomputable section
namespace w419881.w160956
open MvPolynomial PrimeSpectrum Topology Set
def v758983 {α : Type} [Zero α] {m : ℕ} (y : Fin m → α) (i : ℕ) : α := if h : i < m then y ⟨i, h⟩ else 0
theorem w820160 {K : Type} [Field K] {m : ℕ} (e : ℕ → K) (y : Fin m → K) :
    (eval₂Hom (ev e) y).comp (ev (w281353 (fun i => C (X i)) (v758983 X) : ℕ → MvPolynomial (Fin m) (MvPolynomial ℕ ℤ))) = ev (w281353 e (v758983 y)) := by
  rw [w608961]
  refine congrArg ev (_root_.funext fun n => ?_)
  simp only [Function.comp_apply, w281353, v758983]
  split_ifs
  · rw [eval₂Hom_C, w695311]
  · rw [eval₂Hom_X']
  · rw [map_zero]
theorem v748064 (φ : w387038) : ∀ n, ∃ s, IsConstructible s ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (e : ℕ → K), φ.v795985 K n e ↔ v749107 (ev e) ∈ s := by
  induction φ with
  | add => exact fun _ => ⟨_, w179061 (X 0 + X 1 - X 2), fun K _ _ e => show e 0 + e 1 = e 2 ↔ ev e _ = 0 by rw [map_sub, map_add, w695311, w695311, w695311, sub_eq_zero]⟩
  | mul => exact fun _ => ⟨_, w179061 (X 0 * X 1 - X 2), fun K _ _ e => show e 0 * e 1 = e 2 ↔ ev e _ = 0 by rw [map_sub, map_mul, w695311, w695311, w695311, sub_eq_zero]⟩
  | one => exact fun _ => ⟨_, w179061 (X 0 - 1), fun K _ _ e => show e 0 = 1 ↔ ev e _ = 0 by rw [map_sub, map_one, w695311, sub_eq_zero]⟩
  | not φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    exact ⟨sᶜ, hs.compl, fun K _ _ e => not_congr (h K e)⟩
  | and φ ψ ih ih' =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    obtain ⟨s', hs', h'⟩ := ih' n
    exact ⟨s ∩ s', hs.inter hs', fun K _ _ e => and_congr (h K e) (h' K e)⟩
  | ex φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    obtain ⟨T, rfl⟩ := w663145 hs
    obtain ⟨m, hm⟩ := v616128 T
    refine ⟨_, w922972 (w237376 (ev (w281353 (fun i => C (X i)) (v758983 X) : ℕ → MvPolynomial (Fin m) (MvPolynomial ℕ ℤ))) hs), fun K _ _ e => ⟨fun ⟨e', h'⟩ => ?_, ?_⟩⟩
    · refine ⟨v749107 (eval₂Hom (ev e) fun i : Fin m => e' i), ?_, ?_⟩
      · rw [mem_preimage, w961085, w820160]
        refine hm K _ _ (fun i hi => ?_) ((h K _).1 h')
        have : i / 2 < m := (Nat.div_le_self i 2).trans_lt hi
        simp only [w281353, v758983, this, dite_true]
      · rw [w961085]
        exact congrArg v749107 (RingHom.ext fun r => eval₂Hom_C _ _ r)
    · rintro ⟨q, ⟨t, ht, h1, h2⟩, hq⟩
      obtain ⟨y, w223984, y2⟩ := v288850 (ev e) q hq h2
      exact ⟨v758983 y, (h K _).2 ⟨t, ht, fun p hp => (RingHom.congr_fun (w820160 e y) p).symm.trans (w223984 _ (h1 p hp)), fun z => y2 ((RingHom.congr_fun (w820160 e y) _).trans z)⟩⟩
  | all φ ih =>
    intro n
    choose s hs h using ih
    exact ⟨_, IsConstructible.biInter (finite_Iio n.unpair.2) fun i _ => hs (Nat.pair n.unpair.1 i), fun K _ _ e =>
      (forall₂_congr fun i _ => h _ K e).trans mem_iInter₂.symm⟩
  | w876644 f r _ _ φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih (f n)
    refine ⟨_, w237376 (ev fun i => X (r n i)) hs, fun K _ _ e => (h K _).trans ?_⟩
    rw [mem_preimage, w961085, w608961, show (ev e ∘ fun i => X (r n i)) = fun i => e (r n i) from _root_.funext fun i => w695311 e _]

theorem w745872 : w419881.w753096 := fun φ n => by
  obtain ⟨s, hs, h⟩ := v748064 φ n
  obtain ⟨T, rfl⟩ := w663145 hs
  exact ⟨T, h⟩
end w419881.w160956
