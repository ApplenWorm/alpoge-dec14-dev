module

public import P.M01645
public import P.M90789
public import P.M10057
public import P.M51577
public import P.M24752
public import P.M52599
public import P.M50030

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w903466

theorem Cone.w186621 {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}
    (S : w357961.w560388.w911996 D) {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, w849085 n (a k)) {F : w131897 → κ → ZMod (p ^ n)} (hF : w369767 F) :
    Cone.v896483 S n (fun i => a (e i)) (fun ω i => F ω (e i)) = Cone.v896483 S n a F := by
  have hU := (w834876 (E := fun k ω => F ω k)).1 hF
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 hU.2 (x := fun k => w255659 S n (a k) fun ω => F ω k) fun k =>
    ⟨(Cone.w005909 S (ha k)).w252960 _ (hU.1 k), (Cone.w005909 S (ha k)).eqv.v062926 (hU.1 k)⟩
  have h := w209780.w200271 e.toEmbedding (t := Finset.univ) (u := fun k => w255659 S n (a k) fun ω => F ω k)
    fun i _ => hmem _
  rw [Finset.map_univ_equiv] at h
  exact h.symm

theorem w178017.w186621 (w : w178017) (P : Nat.Primes) (n : ℕ) {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, w849085 n (a k))
    {E : κ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun ω k => E k ω) :
    w.v896483 P n (fun i => a (e i)) (fun i => E (e i)) = w.v896483 P n a E := by
  by_cases hP : 7 ≤ (P : ℕ)
  · unfold w178017.v896483 w178017.v439092
    simp only [dif_pos hP]
    rw [← w544622, ← w544622]
    congr 1
    exact Cone.w186621 (w.sys P hP) e ha hE
  · unfold w178017.v896483 w178017.v439092
    simp only [dif_neg hP]
    rw [w352282.w131576 (fun _ _ => rfl), w352282.w131576 (fun _ _ => rfl)]

theorem w178017.w937997.v182645 {w : w178017} {sc : w816080} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} {V : κ → w131897 → ℤ} {x : w.A.M.F}
    (ha : ∀ k, w849085 sc.n (a k)) (h : w.w937997 sc a V x) :
    w.w937997 sc (fun i => a (e i)) (fun i => V (e i)) x := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, ?_⟩
  unfold v052466.w953472 at h2 ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) h2
  intro P hP
  simp only [Finset.mem_filter] at hP ⊢
  refine ⟨hP.1, fun hQ => hP.2 ?_⟩
  intro E hE w032394
  have w745764 : w369767 fun ω k => E (e.symm k) ω := by
    have := w063112.w523873 hE (Equiv.arrowCongr e (Equiv.refl _))
    convert this using 1
    funext ω k
    rfl
  have w476890 : ∀ k, v780494 (fun ω => E (e.symm k) ω ≠ w398963 _ (V k) ω) ≤ sc.τ := by
    intro k
    simpa [Equiv.apply_symm_apply] using w032394 (e.symm k)
  have key := hQ (fun k => E (e.symm k)) w745764 w476890
  have w795422 := w.w186621 P sc.n e ha (E := fun k => E (e.symm k)) w745764
  simp only [Equiv.symm_apply_apply] at w795422
  unfold w178017.v896483 at w795422
  rw [w795422]
  exact key

end w883580
