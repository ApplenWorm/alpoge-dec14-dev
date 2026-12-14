module
public import P.M21911
public import P.M42036
public import P.M02951
public import P.M93060

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w185903
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.v705012

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w301409 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (F : ℕ → w541013.w263970 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.v524605 m r F → ∀ (cF : ℕ) (K : w901491 E m r F cF),
      dist (E.S.v040221 (w716325 E.ℛ K.G K.C.w740982))
          (E.S.v040221 (E.w158919 (fun i : {k : Fin K.G.n // 1 ≤ k.1} => K.C.w740982 (K.G.n - i.1.1))
            (fun i => K.G.w990750 i.1.1) fun i => K.G.X i.1.1)) ≤
        Real.sqrt (w979548 m (E.v500975 (F r)) (E.v500975 (F r))) + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨2 * k + 2, ?_⟩
  intro E hE m r F hm1 w677183 hmn hr1 w449104 hch cF K
  classical
  set G := K.G with w281082
  set n := G.n with w955801
  have hn : n = r := K.n_eq
  have hnpos : 0 < n := by omega
  set w603554 : ℕ → E.w.W.M.F := fun j => E.ℛ.w293067 (K.C.w740982 (n - j)) (G.w990750 j) (G.X j) with w328037
  have w553500 : ∀ j, w733139 E.w E.sc E.w229224 E.B m (K.C.w740982 (n - j)) := fun j => K.w050328 _ (Nat.sub_le _ _)
  have w404303 : w369767 fun o (j : Fin n) => G.X j o := by
    have h0 := G.w405995.comp (w904530 (AddMonoidHom.fst _ _) Prod.fst_surjective)
    exact h0
  obtain ⟨hu, hI⟩ := (w834876 (E := fun j : Fin n => G.X j)).1 w404303
  have w057948 : ∀ j : Fin n, w668408 E.w E.sc m (G.w990750 j) := fun j => (K.adm j j.2).1
  haveI := E.w.toExt.w175832
  obtain ⟨𝒦, hK, w275887, -⟩ := w525773 (W := E.w.W) hI (x := fun j : Fin n => w603554 j)
    (fun j => ⟨E.ℛ.w252960 _ (w553500 j) (w057948 j) (hu j), E.ℛ.fix _ (w553500 j) (w057948 j) (hu j)⟩)
  have w510912 : ∀ j < n, w603554 j ∈ 𝒦 := fun j hj => w275887 ⟨j, hj⟩
  let emb : {j : Fin n // 1 ≤ j.1} ↪ ℕ := ⟨fun i => i.1.1, fun i i' h => Subtype.ext (Fin.ext h)⟩
  set s : Finset ℕ := (Finset.univ : Finset {j : Fin n // 1 ≤ j.1}).map emb with hs
  have h0s : (0 : ℕ) ∉ s := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
    have : 1 ≤ i.1.1 := i.2
    have hi' : i.1.1 = 0 := hi
    omega
  have hrange : Finset.range n = insert 0 s := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert]
    constructor
    · intro hj
      by_cases h0 : j = 0
      · exact Or.inl h0
      · refine Or.inr (Finset.mem_map.2 ⟨⟨⟨j, hj⟩, Nat.one_le_iff_ne_zero.2 h0⟩, Finset.mem_univ _, rfl⟩)
    · rintro (h0 | h)
      · omega
      · obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
        rw [← hi]
        exact i.1.2
  have hsplit : w716325 E.ℛ G K.C.w740982 = w603554 0 ⊞₂ w381257 s w603554 := by
    show w381257 (Finset.range n) w603554 = _
    rw [hrange]
    exact w357961.w080701.w665105 hK h0s fun j hj => w510912 j (by
      rw [← hrange] at hj
      exact Finset.mem_range.1 hj)
  have w220781 : E.w158919 (fun i : {j : Fin n // 1 ≤ j.1} => K.C.w740982 (n - i.1.1)) (fun i => G.w990750 i.1.1)
      (fun i => G.X i.1.1) = w381257 s w603554 := by
    rw [hs, w357961.w080701.w368836.w200271 hK emb (fun i _ => w510912 _ i.1.2)]
    rfl
  rw [w220781, hsplit]
  refine (w883580.Field.w507421.w429674 E.S.res _ _).trans ?_
  have w046396 : dist (w603554 0 ⊞₂ w381257 s w603554) (w381257 s w603554) ≤ w225675 (w603554 0) := by
    have h := w933315 (w603554 0) (w381257 s w603554) 0 (w381257 s w603554)
    rw [w305512, dist_self, add_zero] at h
    exact h
  refine w046396.trans ?_
  have w009678 : 2 ≤ E.w229224 := le_trans (by omega) hE.1
  have hP : K.C.w740982 (n - 0) = E.v500975 (F r) := by
    rw [Nat.sub_zero, K.w954104 n le_rfl, hn]
  have h1 := w920300.v476373.w169249 E.ℛ (by omega) w009678 (w553500 0) (w553500 0) (w057948 ⟨0, hnpos⟩)
    (hu ⟨0, hnpos⟩)
  rw [w903466.w206583] at h1
  have w860464 := (abs_le.mp h1).2
  change w225675 (w603554 0) ≤ _
  have h2 : w225675 (w603554 0) ^ 2 - w979548 m (E.v500975 (F r)) (E.v500975 (F r)) ≤ E.sc.e * E.sc.T ^ 2 := by
    have h3 : w225675 (w603554 0) ^ 2 - w979548 m (K.C.w740982 (n - 0)) (K.C.w740982 (n - 0)) ≤ E.sc.e * E.sc.T ^ 2 := w860464
    rwa [hP] at h3
  have w512847 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have hZT : E.Z ≤ E.sc.T := by
    have h2 : E.Z ^ (2 * k + 2) ≤ E.sc.T := hE.2.1
    have h3 : E.Z ≤ E.Z ^ (2 * k + 2) := le_self_pow₀ w512847 (by omega)
    linarith
  have w735590 : 0 < E.sc.T := lt_of_lt_of_le one_pos w857782
  have w806963 : 0 < E.Z ^ k := pow_pos (lt_of_lt_of_le one_pos w512847) k
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
    have w236722 : 0 < E.sc.T ^ E.w229224 := pow_pos w735590 _
    have w739492 : 0 < (E.Z ^ k) ^ 2 := pow_pos w806963 2
    have hle : E.sc.T ^ 2 * (E.Z ^ k) ^ 2 ≤ E.sc.T ^ E.w229224 := by
      have a1 : (E.Z ^ k) ^ 2 ≤ (E.sc.T ^ k) ^ 2 :=
        pow_le_pow_left₀ w806963.le (pow_le_pow_left₀ (by linarith) hZT k) 2
      have a2 : E.sc.T ^ 2 * (E.sc.T ^ k) ^ 2 = E.sc.T ^ (2 * k + 2) := by ring
      have a3 : E.sc.T ^ (2 * k + 2) ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ w857782 hE.1
      nlinarith [pow_pos w735590 2]
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (sq_nonneg _)
      _ = E.sc.T ^ 2 / E.sc.T ^ E.w229224 := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ ((E.Z ^ k) ^ 2)⁻¹ := by
          rw [div_le_iff₀ w236722, inv_mul_eq_div, le_div_iff₀ w739492]
          exact hle
      _ = ((E.Z ^ k)⁻¹) ^ 2 := (inv_pow _ _).symm
  set g := w979548 m (E.v500975 (F r)) (E.v500975 (F r))
  set ε := (E.Z ^ k)⁻¹
  have hε : 0 ≤ ε := inv_nonneg.2 w806963.le
  have hsq : w225675 (w603554 0) ^ 2 ≤ (Real.sqrt g + ε) ^ 2 := by
    have hg : g ≤ Real.sqrt g ^ 2 := by
      rcases le_or_gt 0 g with h | h
      · rw [Real.sq_sqrt h]
      · nlinarith [sq_nonneg (Real.sqrt g)]
    nlinarith [Real.sqrt_nonneg g, h2, w251178]
  exact (pow_le_pow_iff_left₀ (w903466.w603083 _) (add_nonneg (Real.sqrt_nonneg g) hε) two_ne_zero).1 hsq

end w920300.w185903

end
