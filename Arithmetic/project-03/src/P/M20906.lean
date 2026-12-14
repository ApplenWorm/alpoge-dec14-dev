module
public import P.M05217
public import P.M81372
public import P.M44847

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 NumberField w351061

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {α : Type} [Fintype α]
  {e : α → K} {m : ℕ} {G : ℕ → ℕ} {i b : ℕ}

private theorem w085321 {L V : Type} [Field L] [AddCommGroup V] [Module L V] {M : ℕ} {β : Fin M → V}
    (hβ : LinearIndependent L β) {y z : Fin M → L}
    (h : ∑ j, y j • β j = ∑ j, z j • β j) : y = z := by
  have := Fintype.linearIndependent_iff.mp hβ (y - z) (by simp [sub_smul, Finset.sum_sub_distrib, h])
  exact funext fun j => sub_eq_zero.mp (this j)

private theorem w533510 (hG : w767388 G) (hα : Nat.card α ≤ G^[i] b) (hm : m ≤ G^[i] b) {M : ℕ}
    {β : Fin M → K} {T : (Fin m → α) → Fin M → F} (hT : ∀ τ j, ht (T τ j) ≤ J)
    (w706548 : ∀ τ, ∏ l, e (τ l) = ∑ j, T τ j • β j) {w : K} (hw : w700619 F J e m (G^[i] b) w) :
    ∃ y : Fin M → F, (∀ j, (w438057 F J).size (y j) ≤ G^[i + 3] b) ∧ w = ∑ j, y j • β j := by
  obtain ⟨c, hc, rfl⟩ := hw
  refine ⟨fun j => ∑ τ, c τ * T τ j, fun j => ?_, ?_⟩
  · have hcard : (Finset.univ : Finset (Fin m → α)).card ≤ G^[i + 2] b :=
      hG.up (hG.w877672 (hG.w118296 (hG.w623132 hm) hα)) (by omega)
    refine (w438057 F J).v812981 hG hcard fun τ _ => (w438057 F J).v904578 hG (hG.up (hc τ) (by omega)) ?_
    have w857782 : (w438057 F J).size (T τ j) ≤ 1 :=
      w165395.mpr (by rw [Nat.cast_one, one_mul]; exact (hT τ j).trans (le_max_right 1 J))
    exact w857782.trans hG.v207317
  · simp only [w706548, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm

theorem w839453.w121784 (hG : w767388 G) (he : w839453 F m e J) (hα : Nat.card α ≤ G^[i] b)
    (hm : m ≤ G^[i] b) {ι : Type*} [Fintype ι] (hι : Nat.card ι ≤ G^[i] b) {u : ι → K} {w : K}
    (hu : ∀ a, w700619 F J e m (G^[i] b) (u a)) (hw : w700619 F J e m (G^[i] b) w)
    (h : w ∈ Submodule.span F (Set.range u)) :
    ∃ c : ι → F, (∀ a, (w438057 F J).size (c a) ≤ G^[i + 10] b) ∧ w = ∑ a, c a • u a := by
  classical
  obtain ⟨M, β, hβ, hT⟩ := he
  choose T w438916 w706548 using hT
  choose y hy w754174 using fun a => w533510 hG hα hm w438916 w706548 (hu a)
  obtain ⟨z, hz, hzeq⟩ := w533510 hG hα hm w438916 w706548 hw
  set A : Matrix (Fin M) ι F := Matrix.of fun j a => y a j
  have w020695 : ∀ d : ι → F, ∑ a, d a • u a = ∑ j, (A.mulVec d) j • β j := by
    intro d
    simp only [w754174, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul, A, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm]
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h
  have w751396 : ∃ c, A.mulVec c = z := ⟨d, w085321 hβ (by rw [← w020695 d, hd, hzeq])⟩
  obtain ⟨c, hc, w970366⟩ := w543328 hG (i := i + 3) (A := A)
    (hG.up hι (by omega)) (fun k l => hy l k) hz w751396
  refine ⟨c, fun a => hG.up (hc a) (by omega), ?_⟩
  rw [w020695, w970366, ← hzeq]

end w439130.w250134
