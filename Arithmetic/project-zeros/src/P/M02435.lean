module

public import P.M61085
public import P.M15290
public import P.M39815
public import P.M90421
public import P.M88747
public import P.M50030
public import P.M26091
public import P.M68071
public import P.M80661

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w147186
open w357961 w357961.w080701 w357961.w080701.w063112 w357961.w560388 w903466 v767560 Matrix w920300.w296662

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : w672285 W (m + 1)} {Z : Fin (r + 1) → w131897 → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem w582534 (hξ : w092834 S U lam m ξ) (w512847 : w369767 fun ω α => Z α ω) (x : v608917 p) (a) :
    v050344 (fun ω α => Z α ω) (ξ Z (w846005 r x) a) := by
  intro g hg
  rw [hξ.2.w163620 Z (w846005 r x) _ g w512847
    (w920300.w296662.w565755.v249888.w413537.w008069 (by rw [w507908]; exact isUnit_one))]
  have e : (fun α => w205776 g (Z α)) = Z := by
    funext α ω
    exact congrArg (fun F => F ω α) hg
  rw [e]

theorem w530266 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hc : w228431 (m + 1) c) (w512847 : w369767 fun ω α => Z α ω) (x : v608917 p) (B : w036615) {i : Fin (r + 1)}
    (w908846 : ∀ l, l ≠ i → c l = 0) :
    -w790473 p (m + 1) (w908345 c U) ≤ w530770 (ξ Z (w846005 r x) (v133105 (m + 1) c)) (B.v480196 W) := by
  classical
  set F : w131897 → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => Z α ω with w517647
  set f := ξ Z (w846005 r x) (v133105 (m + 1) c) with w388461
  have hfix : v050344 F f := w582534 S hξ w512847 x _
  obtain ⟨K, hK⟩ := w512847.1.w205776 B.g⁻¹
  have hd : Disjoint B.I (K \ B.I) := Finset.disjoint_sdiff
  have hsplit := w352282.w765380 B.g hd
  have hneg : B.v480196 W = (⟨B.g, K \ B.I⟩ : w036615).top W ⊞₂ (⟨B.g, B.I ∪ (K \ B.I)⟩ : w036615).v480196 W :=
    (hsplit.w076362 (W := W)).2.2
  have step₁ : w530770 f ((⟨B.g, K \ B.I⟩ : w036615).top W) +
      w530770 f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : w036615).v480196 W) ≤ w530770 f (B.v480196 W) := by
    rw [hneg]
    exact w828581 _ _ _
  have hloc : Loc (w205776 B.g (w886509 (K \ B.I))) := (w977788 _).w205776 B.g
  have w243587 : w406324 ((⟨B.g, K \ B.I⟩ : w036615).top W) := by
    rw [w036615.v385934, w700113 B.g (w977788 _)]
    exact (w866599 hloc).w982659 hloc
  have step₂ : 0 ≤ w530770 f ((⟨B.g, K \ B.I⟩ : w036615).top W) := by
    have h := w445215.w784688 S hU hUI ok hξ hc x
    exact w398690 h.1 h.2 w512847 w243587
  have hIs : (⟨B.g, B.I ∪ (K \ B.I)⟩ : w036615).Is (w205776 B.g (w886509 (B.I ∪ (K \ B.I)))) := by
    have h₀ : (w036615.v114596 (B.I ∪ (K \ B.I))).Is (w886509 (B.I ∪ (K \ B.I))) :=
      w063112.w420725.2 (w787874 _)
    simpa [w036615.move, w036615.v114596] using w063112.w745077 h₀ B.g
  have hKL : K ⊆ B.I ∪ (K \ B.I) := fun k hk => by
    by_cases h : k ∈ B.I
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hk, h⟩)
  have key : ∀ ν ν' : w131897, w886509 (B.I ∪ (K \ B.I)) ν = w886509 (B.I ∪ (K \ B.I)) ν' →
      w205776 B.g⁻¹ F ν = w205776 B.g⁻¹ F ν' := by
    intro ν ν' hν
    have w350047 : w886509 K ν = w886509 K ν' := funext fun k => congrFun hν ⟨k.1, hKL k.2⟩
    rw [← w977548 hK ν, ← w977548 hK ν', w350047]
  have w887846 : w704569 F (w205776 B.g (w886509 (B.I ∪ (K \ B.I)))) := by
    intro ω ω' hω
    calc F ω = w205776 B.g (w205776 B.g⁻¹ F) ω := by rw [w099624]
      _ = w205776 B.g⁻¹ F (B.g.1.symm ω) := rfl
      _ = w205776 B.g⁻¹ F (B.g.1.symm ω') := key _    _ hω
      _ = w205776 B.g (w205776 B.g⁻¹ F) ω' := rfl
      _ = F ω' := by rw [w099624]
  have w408410 : (⟨B.g, B.I ∪ (K \ B.I)⟩ : w036615).w662836 f := (hfix.mono w887846).on hIs.ge
  have w440857 : w530770 f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : w036615).top W) +
      w530770 f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : w036615).v480196 W) = 0 :=
    ((w036615.w224517 (W := W) _).w584887 _).1 (w036615.w626181 w408410)
  have w051239 : w369767 (w205776 B.g (w886509 (B.I ∪ (K \ B.I)))) := (w824000 _).w205776 B.g
  have w783908 : w530770 f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : w036615).top W) ≤ w790473 p (m + 1) (w908345 c U) := by
    rw [hIs.top, w044525]
    obtain ⟨k, Y, hind, h₁, h₂⟩ := w883580.Cone.w154760 w051239 w512847 w887846
    rw [w715882 h₂ h₁]
    exact w786525.w726430 S hU hUI ok hξ hc w512847 x hind w908846
  linarith

def w777070 (s : Finset (Fin (r + 1))) (c : Fin (r + 1) → ℕ → ℝ≥0) : Fin (r + 1) → ℕ → ℝ≥0 :=
  fun l k => if l ∈ s then c l k else 0

omit [NeZero p] [W.IsDense] in
theorem w905405 {n : ℕ} (hc : w228431 n c) (s : Finset (Fin (r + 1))) : w228431 n (w777070 s c) := by
  refine ⟨fun l a b hab => ?_, fun l j hj => ?_⟩
  · by_cases h : l ∈ s
    · simpa [w777070, h] using hc.1 l hab
    · simp [w777070, h]
  · by_cases h : l ∈ s <;> simp [w777070, h, hc.2 l j hj]

omit [NeZero p] [W.IsDense] in
theorem w177421 {n : ℕ} {j : Fin (r + 1)} {s : Finset (Fin (r + 1))} (hj : j ∉ s) :
    v133105 n (w777070 (insert j s) c) = v133105 n (w777070 {j} c) + v133105 n (w777070 s c) := by
  funext q
  simp only [v133105, w777070, Pi.add_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : q.1 = j
  · subst h1
    simp [hj]
  · by_cases h2 : q.1 ∈ s <;> simp [h1, h2]

omit [NeZero p] [W.IsDense] in
theorem w512274 {n : ℕ} : w883580.Cone.v296260 p n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  unfold w883580.Cone.v296260
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : w883580.v036057 p ((0 : ℕ → ℝ → ℝ≥0) k) = 0 := by
    funext μ
    simp [w883580.v036057]
  rw [h]
  simp [w254600]

omit [NeZero p] [W.IsDense] in
theorem w235709 {n : ℕ} {j : Fin (r + 1)} {s : Finset (Fin (r + 1))} (hj : j ∉ s) :
    w790473 p n (w908345 (w777070 (insert j s) c) U) = w790473 p n (w908345 (w777070 {j} c) U) + w790473 p n (w908345 (w777070 s c) U) := by
  unfold w790473
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : l = j
  · subst h1
    have z₁ : w908345 (w777070 s c) U l = 0 := by
      funext k μ
      simp [w908345, w777070, hj]
    have z₂ : w908345 (w777070 (insert l s) c) U l = w908345 (w777070 {l} c) U l := by
      funext k μ
      simp [w908345, w777070]
    rw [z₁, z₂, w512274, add_zero]
  · have z₁ : w908345 (w777070 {j} c) U l = 0 := by
      funext k μ
      simp [w908345, w777070, h1]
    have z₂ : w908345 (w777070 (insert j s) c) U l = w908345 (w777070 s c) U l := by
      funext k μ
      simp [w908345, w777070, h1]
    rw [z₁, z₂, w512274, zero_add]

theorem w657752 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hc : w228431 (m + 1) c) (w512847 : w369767 fun ω α => Z α ω) (x : v608917 p) (B : w036615) :
    -w790473 p (m + 1) (w908345 c U) ≤ w530770 (ξ Z (w846005 r x) (v133105 (m + 1) c)) (B.v480196 W) := by
  have hframe : w012146 (w846005 r x) :=
    w920300.w296662.w565755.v249888.w413537.w008069 (by rw [w507908]; exact isUnit_one)
  have key : ∀ s : Finset (Fin (r + 1)), -w790473 p (m + 1) (w908345 (w777070 s c) U) ≤
      w530770 (ξ Z (w846005 r x) (v133105 (m + 1) (w777070 s c))) (B.v480196 W) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact w530266 S hU hUI ok hξ (w905405 hc ∅) w512847 x B (i := 0) fun l _ => by
        funext k
        simp [w777070]
    | insert j s hj ih =>
      have h1 := w530266 S hU hUI ok hξ (w905405 hc {j}) w512847 x B (i := j) fun l hl => by
        funext k
        simp [w777070, hl]
      have h2 := w828581 (B.v480196 W) (ξ Z (w846005 r x) (v133105 (m + 1) (w777070 {j} c)))
        (ξ Z (w846005 r x) (v133105 (m + 1) (w777070 s c)))
      rw [w044525 (B.v480196 W), w044525 (B.v480196 W), w044525 (B.v480196 W)] at h2
      have w081924 : ξ Z (w846005 r x) (v133105 (m + 1) (w777070 {j} c) + v133105 (m + 1) (w777070 s c)) =
          ξ Z (w846005 r x) (v133105 (m + 1) (w777070 {j} c)) ⊞₂ ξ Z (w846005 r x) (v133105 (m + 1) (w777070 s c)) :=
        hξ.2.add Z (w846005 r x) (v133105 (m + 1) (w777070 {j} c)) (v133105 (m + 1) (w777070 s c)) w512847 hframe
      rw [w177421 hj, w235709 hj, w081924]
      linarith
  have e : w777070 Finset.univ c = c := by
    funext l k
    simp [w777070]
  simpa [e] using key Finset.univ

end w920300.w047857.w147186
