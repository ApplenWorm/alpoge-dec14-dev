import P.M30414

noncomputable section

namespace w439130.w893729.Val

open w902588

namespace w294094

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (y : w877358 k K)

theorem w235817 (hM : w458836) {ι : Type} (t : Finset ι) (n : ℤ) (f : ι → K)
    (h : ∀ j ∈ t, y.v494659 n (f j)) : y.v494659 (t.card * n) (∏ j ∈ t, f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact Or.inr (by simp [y.v976526 hM])
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := y.w058150 hM (h j (Finset.mem_insert_self j t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact y.w826404 (le_of_eq (by push_cast; ring)) this

theorem w830022 (hM : w458836) {n : ℤ} {a : K} (ha : y.v494659 n a) (m : ℕ) : y.v494659 (m * n) (a ^ m) := by
  have := w235817 y hM (Finset.range m) n (fun _ => a) (fun _ _ => ha)
  simpa using this

end w294094

open w294094 in
theorem w899062 : w159355 := by
  intro hc hO hT k K _ _ _ _ X s b hb w φ hφ i
  have hM := hc.w633397
  have hA := hc.w252861
  have hC := hc.w041664
  obtain ⟨-, -, -, -, hy⟩ := hO k K X s b hb
  have hφ' : ∀ y : w877358 k K, y.v494659 (-((w : ℤ) * X.K y)) φ := by
    intro y
    have := ((hc.w335429 k K _ φ).1 hφ) y
    simpa using this
  have hfin : ∀ y : w877358 k K, y.v494659 0 X.x → y.v494659 0 (φ * v809484 X b ^ w) := by
    intro y hx
    have h1 := hc.w701526 k K y X.x hx
    obtain ⟨-, -, hK, hnb, -⟩ := (hy y).2 (y.val X.x) h1
    have hz : ∀ j, y.v494659 0 (X.x - algebraMap k K (b j)) := fun j => y.w305260 hM hA hx (y.w133803 hC _)
    have w450383 : y.v494659 (X.K y) (v809484 X b) := by
      by_cases hr : y.val X.x ∈ Set.range b
      · obtain ⟨i₀, hi₀⟩ := hr
        unfold v809484
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h2 := y.w058150 hM (n := y.v121985 (X.x - algebraMap k K (b i₀))) (Or.inr le_rfl)
          (w235817 y hM (Finset.univ.erase i₀) 0 _ fun j _ => hz j)
        refine y.w826404 ?_ h2
        rw [hK, hi₀]
        omega
      · rw [hnb hr]
        have := w235817 y hM Finset.univ 0 _ fun j _ => hz j
        simpa [v809484] using this
    have := y.w058150 hM (hφ' y) (w830022 y hM w450383 w)
    exact y.w826404 (le_of_eq (by ring)) this
  have hinf : ∀ y : w877358 k K, ¬y.v494659 0 X.x →
      y.v494659 (2 * w - w * s) (φ * v809484 X b ^ w) ∧ y.v121985 X.x = -1 := by
    intro y hx
    obtain ⟨hK, ho⟩ := (hy y).1 hx
    have w450383 : y.v494659 (s * (-1)) (v809484 X b) := by
      have := w235817 y hM Finset.univ (-1) (fun j => X.x - algebraMap k K (b j))
        fun j _ => Or.inr (le_of_eq (ho (b j)).symm)
      simpa [v809484] using this
    have w402477 := hφ' y
    rw [hK] at w402477
    refine ⟨y.w826404 (le_of_eq (by ring)) (y.w058150 hM w402477 (w830022 y hM w450383 w)), ?_⟩
    simpa using ho 0
  obtain ⟨w351038, w795580⟩ := hT k K X ((φ * v809484 X b ^ w) ^ i) fun y hx => by
    simpa using w830022 y hM (hfin y hx) i
  refine ⟨w351038, w795580 _ fun y hx => ?_⟩
  obtain ⟨w112245, w472461⟩ := hinf y hx
  refine y.w826404 (le_of_eq ?_) (w830022 y hM w112245 i)
  rw [w472461]
  push_cast [Nat.cast_sub hb.two]
  ring

end w439130.w893729.Val
