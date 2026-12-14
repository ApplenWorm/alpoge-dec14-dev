module
public import P.M13040

@[expose] public section

noncomputable section
namespace w439130.w364882.Order
open MvPolynomial w439130.V.w618655

variable (E : w198150) {G : ℕ → ℕ}

def w344987 {g m : ℕ} (z : Fin g → E.K) (j : Fin m → E.K) (d : E.K) :
    (Fin g ⊕ (Fin m × Fin m)) × Fin m → E.K :=
  fun q => Sum.elim (fun k => z k * j q.2) (fun p => if p.1 = q.2 then -d * j p.2 else 0) q.1

theorem w691595 {g m : ℕ} (z : Fin g → E.K) (j : Fin m → E.K) (d : E.K)
    (a : Fin g ⊕ (Fin m × Fin m) → E.K) (i : Fin m) :
    ∑ q, a q * w344987 E z j d (q, i) =
      (∑ k, a (Sum.inl k) * z k) * j i - d * ∑ n, a (Sum.inr (i, n)) * j n := by
  simp only [w344987, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero,
    Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [Finset.sum_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem w438820 {m : ℕ} {j : Fin m → E.K} {e w : E.K} (he : e ∈ w978860 E.y)
    (hw : w ∈ Submodule.span (w978860 E.y) (Set.range j)) : e * w ∈ Submodule.span (w978860 E.y) (Set.range j) := by
  have h := Submodule.smul_mem _ (⟨e, he⟩ : w978860 E.y) hw
  simpa [Subalgebra.smul_def] using h

theorem w671404 (hG : w767388 G) (hS : w991617 G) (hK : v983226 G) {g m s : ℕ} {z : Fin g → E.K}
    {j : Fin m → E.K} {O : Subring E.K} {d : E.K} {J : Set E.K}
    (hO : (O : Set E.K) = Submodule.span (w978860 E.y) (Set.range z)) (w579870 : d ≠ 0)
    (w513829 : ∀ x, x ∈ J ↔ x ∈ Submodule.span (w978860 E.y) (Set.range j)) (w213934 : d ∈ J) (w417243 : ∀ x ∈ J, x ∈ O)
    (hs1 : 1 ≤ s) (hτ : Fintype.card E.τ ≤ s) (hgs : g ≤ s) (hms : m ≤ s) (hzs : ∀ k, w854558 s E.y (z k))
    (hjs : ∀ i, w854558 s E.y (j i)) (hds : w854558 s E.y d) :
    ∃ z' : Fin (G (G^[3] s)) → E.K, (∀ r, w854558 (G^[10] s) E.y (z' r)) ∧
      (Submodule.span (w978860 E.y) (Set.range z') : Set E.K) = w036980 J := by
  classical
  have w571516 := hS.1.1
  have hR := hS.1.2.1
  have hle : ∀ i k, i ≤ k → G^[i] s ≤ G^[k] s := fun i k hik => hG.w324033 hik le_rfl
  have w986095 : ∀ i, w854558 (G s) E.y (E.y i) := (w571516 E s _ _ hds hds).2.2.2.2.1
  have hy : ∀ n, 1 ≤ n → ∀ i, w854558 (G^[n] s) E.y (E.y i) := fun n hn i =>
    w968506 (w986095 i) (hle 1 n hn)
  have hfv : E.w889322 (G^[3] s) (w344987 E z j d) := by
    refine ⟨hτ.trans (hle 0 3 (by norm_num)), ?_, ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      have h1 : m * m ≤ G^[1] s := hG.v904578 (i := 0) hms hms
      have h2 : g + m * m ≤ G^[2] s := hG.v707039 (hgs.trans (hle 0 1 (by norm_num))) h1
      exact hG.v904578 h2 (hms.trans (hle 0 2 (by norm_num)))
    · rintro ⟨k | ⟨i', n⟩, i⟩
      · exact w968506 (w571516 E s _ _ (hzs k) (hjs i)).2.1 (hle 1 3 (by norm_num))
      · simp only [w344987, Sum.elim_inr]
        split_ifs
        · have hnd : w854558 (G s) E.y (-d) := (w571516 E s _ _ hds hds).2.2.1
          have h := (w571516 E (G s) _ _ hnd (w968506 (hjs n) (hle 0 1 (by norm_num)))).2.1
          exact w968506 h (hle 2 3 (by norm_num))
        · simpa using w968506 ((w571516 E s _ _ hds hds).2.2.2.2.2 0 (by simp)) (hle 1 3 (by norm_num))
  have hκ : Fintype.card (Fin g ⊕ (Fin m × Fin m)) ≤ G^[3] s := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have h1 : m * m ≤ G^[1] s := hG.v904578 (i := 0) hms hms
    exact (hG.v707039 (hgs.trans (hle 0 1 (by norm_num))) h1).trans (hle 2 3 (by norm_num))
  have hfy : E.w889322 (G^[3] s) E.y :=
    ⟨hτ.trans (hle 0 3 (by norm_num)), hτ.trans (hle 0 3 (by norm_num)), hy 3 (by norm_num)⟩
  obtain ⟨b, hb, w050337, w264725⟩ := w485986 hK E E.y _ hfy hfv hκ
  have hrel : ∀ r i, (d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k) * j i =
      ∑ n, aeval E.y (b r (Sum.inr (i, n))) * j n := fun r i => by
    have h := w050337 r i
    rw [w691595] at h
    rw [mul_assoc, sub_eq_zero.mp h, ← mul_assoc, inv_mul_cancel₀ w579870, one_mul]
  have hz' : ∀ r, w854558 (G^[10] s) E.y (d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k) := fun r => by
    have hβ : ∀ q, w854558 (G^[5] s) E.y (aeval E.y (b r q)) := fun q =>
      w722959 hR E (g := G^[4] s) (hy 4 (by norm_num)) (hb r q)
    have hsum := w634242 hR E (g := G^[6] s) (fun k =>
      (w571516 E (G^[5] s) _ _ (hβ (Sum.inl k)) (w968506 (hzs k) (hle 0 5 (by norm_num)))).2.1)
      (hs1.trans (hle 0 6 (by norm_num)))
    have w376869 : w854558 (G^[8] s) E.y (∑ k, aeval E.y (b r (Sum.inl k)) * z k) := by
      refine w968506 hsum ?_
      rw [Fintype.card_fin, show G^[8] s = G (G^[7] s) from Function.iterate_succ_apply' G 7 s]
      exact hG.1 (hG.v707039 le_rfl (hgs.trans (hle 0 6 (by norm_num))))
    have hinv := (w571516 E (G^[8] s) _ _ (w968506 hds (hle 0 8 (by norm_num))) w376869).2.2.2.1
    exact (w571516 E (G^[9] s) _ _ hinv (w968506 w376869 (hle 8 9 (by norm_num)))).2.1
  refine ⟨fun r => d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k, hz', ?_⟩
  ext v
  simp only [SetLike.mem_coe, w036980, Set.mem_ofPred_eq]
  rw [w461551]
  constructor
  · rintro ⟨e, he, rfl⟩ x hx
    obtain ⟨c, hc, rfl⟩ := (w461551 E j).mp ((w513829 x).mp hx)
    rw [w513829, Finset.sum_mul]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [mul_assoc]
    refine w438820 E (he r) ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    refine w438820 E (hc i) ?_
    rw [hrel]
    exact (w461551 E j).mpr ⟨_, fun n => w034204 _, rfl⟩
  · intro w573381
    obtain ⟨a, ha, hva⟩ := (w702140 hO).mp (w417243 _ (w573381 d w213934))
    have w138800 : ∀ i, j i ∈ J := fun i => (w513829 _).mpr (Submodule.subset_span ⟨i, rfl⟩)
    choose e he w806057 using fun i => (w461551 E j).mp ((w513829 _).mp (w573381 (j i) (w138800 i)))
    obtain ⟨f, hf, w827350⟩ := w264725 (Sum.elim a fun p => e p.1 p.2) (by rintro (k | p) <;> simp [ha, he])
      (fun i => by
        rw [w691595]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [← hva, ← w806057 i]
        ring)
    refine ⟨f, hf, ?_⟩
    have hv' : v = d⁻¹ * ∑ k, a k * z k := by rw [← hva]; field_simp
    rw [hv']
    have ha' : ∀ k, a k = ∑ r, f r * aeval E.y (b r (Sum.inl k)) := fun k => by
      have h := w827350 (Sum.inl k)
      simpa using h
    have hsum : ∑ k, a k * z k = ∑ r, f r * ∑ k, aeval E.y (b r (Sum.inl k)) * z k := by
      simp_rw [ha']
      exact w522181 E f _ z
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

end w439130.w364882.Order
