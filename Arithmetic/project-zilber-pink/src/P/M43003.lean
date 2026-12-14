import P.M50720
import P.M10892

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.H.w328453
open w810138.w250134 w581521.N w399838.w293061
open w299695 (E w633640 w579519 w848451 w524132)
attribute [local irreducible] w299695.E
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {n X Y : ℕ}

def w922881 (x : Fin n → K) (Φ : Finset K) (Y : ℕ) : Prop := ∃ (Ψ B : Finset K) (N A : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧
  (0 < A ∧ N ≤ Y ∧ A ≤ Y ∧ Ψ.card ≤ Y) ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ w943200 x ψ Y) ∧ (∀ b ∈ B, w943200 x b Y) ∧
    ∀ a, ∃ t, w534253 x Ψ B N a t ∧ ∀ i, w943200 t (A * x i) Y
section
open Polynomial
theorem w082750 {x : Fin n → K} {φ : K} (h : w943200 x φ X) : ∃ s : Finset K, s.card ≤ X ∧ (∀ r ∈ s, w943200 x r X) ∧
    ∀ (L : Type) [Field L] (j : K →+* L) (ι : L ≃+* L), (∀ i, ι (j (x i)) = j (x i)) → ∃ r ∈ s, j r = ι (j φ) := by
  classical
  obtain ⟨P, w097175, e⟩ := h
  have p0 := (w097175.1.map (w059768 x)).ne_zero
  obtain ⟨s, s1, s2⟩ := w025910 w097175 x
  refine ⟨s, s1, fun r hr => ⟨P, w097175, (s2 r).1 hr⟩, fun L _ j ι hι => ?_⟩
  have z : ((P.map (w059768 x)).map j).IsRoot (ι (j φ)) := by
    have := congrArg ((ι : L →+* L).comp j) e
    rwa [hom_eval₂, map_zero, show ((ι : L →+* L).comp j).comp (w059768 x) = j.comp (w059768 x) from RingHom.ext
      (w713358 (((ι : L →+* L).comp j).eqLocus j) hι), ← eval_map, ← Polynomial.map_map] at this
  obtain ⟨r, hr⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot p0 z
  exact ⟨r, (s2 r).2 ((eval_map _ _).symm.trans ((isRoot_map_iff j.injective).1 (hr ▸ z))), hr⟩

theorem w841750 {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x) {F : MvPolynomial (Fin (n + 1)) ℤ} (w042989 : F ≠ 0) (hX : w524132 X)
    (w974855 : n + 1 ≤ X) (hF : w036596.v071449 F X) : ∃ (x' : Fin n → K) (P : Finset K) (y : K) (N : ℕ) (S : Multiset K) (μ : ℕ) (ν : ℤ) (k : ℕ), 0 < N ∧
      (N ≤ E 5 X ∧ P.card ≤ E 5 X ∧ ∀ i, w943200 (fun o : Option (Fin n) => o.elim y x') (μ * x i) (E 5 X)) ∧
      (∀ i, w943200 x (x' i) (E 5 X)) ∧ w943200 x y (E 5 X) ∧ y ∈ P ∧ (∀ p ∈ P, p ≠ 0 ∧ w943200 x' (p - y) (E 5 X)) ∧
      (∀ A : Subring K, (∀ i, x' i ∈ A) → y ∈ A → (N : K)⁻¹ ∈ A → ∀ i, x i ∈ A) ∧ (∀ p ∈ S, p ∈ P) ∧ μ ∣ N ∧ ν ∣ N ∧
      (μ : ℤ) ^ k * w059768 x F = ν * S.prod := by
  classical
  obtain ⟨c, ν, Q, w095620, hc, hd, dX, hl, hQ, ev⟩ := w036596.w381272 w172155.v527400 v783589.w381272 w042989 hF
  replace ev := ev K (fun i => x i - c i * (x 0 / c 0)) (x 0 / c 0)
  simp only [sub_add_cancel] at ev
  have c0 : (c 0 : K) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  replace hQ : ∀ k, w036596.v071449 (Q.coeff k) (E 1 X) := fun k => w036596.w172116 (hQ k) (v357555 hX)
  have h1 := hX.E 1
  have h2 := h1.E 1
  have h3 := h2.E 1
  have l1 := w633640 1 X
  have w079641 := w633640 1 (E 1 X)
  have w166225 := w633640 1 (E 1 (E 1 X))
  have w924829 : E 1 (E 1 (E 1 (E 1 (E 1 X)))) ≤ E 5 X := by simp only [w579519]; rfl
  have w285968 : E 1 (E 1 (E 1 X)) ≤ E 5 X := ((w633640 1 _).trans (w633640 1 _)).trans w924829
  have w766565 : ∀ i, c i ≤ E 1 (E 1 X) := fun i => (le_trans (hc i).2 (v357555 hX)).trans w079641
  have w986521 : ν.natAbs ≤ E 1 (E 1 X) := le_trans (w036596.w961414 (hl ▸ hQ _)) (v357555 h1)
  have c1 := w766565 0
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, ∀ i, x' i = c 0 * x i.succ - c i.succ * x 0 := ⟨_, fun _ => rfl⟩
  have hw : ∀ i, w943200 x' (c 0 * (x i - c i * (x 0 / c 0))) (E 1 (E 1 X)) := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [mul_div_cancel₀ _ c0, sub_self, mul_zero]
      exact w574175 h2
    · rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ c0, ← hx']
      exact w275473 h2 i
  have lc : w059768 (fun i => x i - c i * (x 0 / c 0)) Q.leadingCoeff = ν := by rw [leadingCoeff, hd, hl, eq_intCast, map_intCast]
  have hr : ∀ ρ ∈ (Q.map (w059768 fun i => x i - c i * (x 0 / c 0))).roots,
      w943200 x' (c 0 ^ w036596.w022064 (E 1 (E 1 X)) * (ν * ρ)) (E 1 (E 1 (E 1 X))) := fun ρ h => w066701 _ _ K x' _ _ _ _ h2 (by rw [Fintype.card_fin]; omega)
    (hc 0).1 c1 hw (lc ▸ lead h1 (by omega) hQ ((eval_map _ ρ).symm.trans (isRoot_of_mem_roots h)))
  have w519884 := (card_roots' (Q.map (w059768 fun i => x i - c i * (x 0 / c 0)))).trans (natDegree_map_le.trans (hd.le.trans dX))
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots, leadingCoeff_map_of_leadingCoeff_ne_zero _
    (lc ▸ Int.cast_ne_zero.2 w095620), lc] at ev
  generalize (Q.map (w059768 fun i => x i - c i * (x 0 / c 0))).roots = Z at hr ev w519884
  obtain ⟨M, w717726⟩ : ∃ M, M = c 0 ^ w036596.w022064 (E 1 (E 1 X)) * (ν * ν).natAbs := ⟨_, rfl⟩
  have M0 : 0 < M := w717726 ▸ mul_pos (pow_pos (hc 0).1 _) (Int.natAbs_pos.2 (mul_ne_zero w095620 w095620))
  have MX : M * c 0 * ν.natAbs ≤ E 1 (E 1 (E 1 X)) := by rw [w717726, Int.natAbs_mul]; exact v357555 h2
  have w064955 : M ≤ E 1 (E 1 (E 1 X)) := by rw [w717726, Int.natAbs_mul]; exact v357555 h2
  have hM : (M : K) = c 0 ^ w036596.w022064 (E 1 (E 1 X)) * (ν * ν) := by
    rw [w717726, Nat.cast_mul, Nat.cast_pow, ← Int.cast_natCast (Int.natAbs _), Int.natAbs_of_nonneg (mul_self_nonneg ν), Int.cast_mul]
  have ln : ∀ {τ : Type} [Fintype τ] {T : τ → K} {a b z : K} (u v : ℤ), w943200 T a (E 1 (E 1 (E 1 X))) → w943200 T b (E 1 (E 1 (E 1 X))) →
      u.natAbs ≤ E 1 (E 1 (E 1 X)) → v.natAbs ≤ E 1 (E 1 (E 1 X)) → z = u * a - v * b → w943200 T z (E 5 X) :=
    fun u v a b c d e => e ▸ (a.v957874 h3 b u v c d).mono w924829
  have m0 : (M : K) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have w314287 : 0 < M * c 0 * ν.natAbs := mul_pos (mul_pos M0 (hc 0).1) (Int.natAbs_pos.2 w095620)
  refine ⟨x', insert (M * x 0) (Z.map fun ρ => M * c 0 * (x 0 / c 0 - ρ)).toFinset, M * x 0, _,
    Z.map fun ρ => M * c 0 * (x 0 / c 0 - ρ), M * c 0, ν, Z.card, w314287, ⟨MX.trans w285968, (Finset.card_insert_le _ _).trans
      ((Nat.succ_le_succ ((Multiset.toFinset_card_le _).trans ((Multiset.card_map _ _).trans_le w519884))).trans
        (le_trans (v357555 (a := X + 1) hX) (by omega))), Fin.cases (ln (c 0) 0 (w275473 h3 none) (w574175 h3) (c1.trans w166225) (Nat.zero_le _)
          (by simp only [Option.elim]; push_cast; ring)) fun i => ln M (-c i.succ) (w275473 h3 (some i)) (w275473 h3 none) w064955
            ((Int.natAbs_neg _).trans_le ((w766565 _).trans w166225)) (by simp only [Option.elim, hx']; push_cast; ring)⟩,
    fun i => ln (c 0) (c i.succ) (w275473 h3 _) (w275473 h3 _) (c1.trans w166225) ((w766565 _).trans w166225) (by rw [hx']; simp; rfl),
    ln M 0 (w275473 h3 0) (w574175 h3) w064955 (Nat.zero_le _) (by simp),
    Finset.mem_insert_self _ _, fun p hp => ?_, fun A a b d => ?_, fun p h => Finset.mem_insert_of_mem (Multiset.mem_toFinset.2 h),
    dvd_mul_right _ _, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)), ?_⟩
  · obtain rfl | hp := Finset.mem_insert.1 hp
    · exact ⟨mul_ne_zero m0 (hx.ne_zero 0), by rw [sub_self]; exact w574175 (hX.E 5)⟩
    obtain ⟨ρ, h, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hp)
    refine ⟨mul_ne_zero (mul_ne_zero m0 c0) fun e => (w042532 hx).v164908 w042989 (ev.symm.trans (mul_eq_zero_of_right _
      (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨ρ, h, e⟩)))), ?_⟩
    refine ln 0 (c 0 * ν) (hr ρ h) (hr ρ h) (Nat.zero_le _) (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact v357555 h2) ?_
    rw [hM]
    push_cast
    field_simp
    ring
  · have x0 : x 0 ∈ A := inv_mul_cancel_left₀ m0 (x 0) ▸ mul_mem (w581756 d w314287 ((dvd_mul_right _ _).mul_right _)) b
    refine Fin.cases x0 fun i => inv_mul_cancel_left₀ c0 (x i.succ) ▸ mul_mem (w581756 d w314287 ((dvd_mul_left _ _).mul_right _)) ?_
    exact sub_add_cancel (c 0 * x i.succ) (c i.succ * x 0) ▸ add_mem (hx' i ▸ a i) (mul_mem (natCast_mem _ _) x0)
  · rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, w576856, ← ev]
    push_cast
    ring

end

theorem w554513 {x : Fin n → K} {Φ : Finset K} (hX : w524132 X) (l : E 1 (E 1 (E 1 X)) ≤ Y)
    (H : ∀ F, F ≠ 0 → w036596.v071449 F (E 1 (E 1 X)) → w922881 x {w059768 x F} Y) (w897715 : Φ.card ≤ X) (hΦ : ∀ φ ∈ Φ, φ ≠ 0 ∧ w943200 x φ X) : w922881 x Φ (E 1 Y) := by
  classical
  choose! s s0 s1 s2 using fun φ (h : φ ∈ Φ) => w082750 (hΦ φ h).2
  obtain ⟨F, w042989, w459039, hF'⟩ := v375454 (T := x) (hX.E 1) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ)) ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ X fun φ m => Finset.card_image_le.trans (s0 φ m)) _).trans (v357555 hX)))
    fun d h => by
    obtain h | h := Finset.mem_union.1 h
    · exact (hΦ d h).2.up 1
    obtain ⟨φ, m, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨r, h', rfl⟩ := Finset.mem_image.1 h
    exact (s1 φ m r h').v121055 hX (hΦ φ m).2
  have hF := fun d h => (hF' d h).v703851
  obtain ⟨Ψ, B, N, A₁, sub, w314287, ⟨w160042, w617143, w020316, w209388⟩, hΨ, hB, H⟩ := H F w042989 w459039
  have w497214 : X ≤ Y := (((w633640 1 X).trans (w633640 1 _)).trans (w633640 1 _)).trans l
  have w234395 := w897715.trans w497214
  have mF := sub (Finset.mem_singleton_self _)
  have w860464 : ∀ ψ ∈ Ψ ∪ Φ, ψ ≠ 0 ∧ w943200 x ψ (E 1 Y) := fun ψ h => ((Finset.mem_union.1 h).elim (hΨ ψ) fun h =>
    (hΦ ψ h).imp_right (·.mono w497214)).imp_right (·.up 1)
  have h2' : ∀ b ∈ B ∪ Finset.image (w059768 x F / ·) _, w943200 x b (E 1 Y) := fun b h => w943200.up
    ((Finset.mem_union.1 h).elim (hB b) fun h => (Finset.forall_mem_image (p := fun b => w943200 x b Y)).2 (fun d m => (hF' d m).mono l) b h) 1
  have h1 := fun ψ h => (w860464 ψ h).imp_right w943200.v703851
  have h2 := fun b h => (h2' b h).v703851
  refine ⟨_, _, N, A₁, Finset.subset_union_right, w314287, ⟨w160042, w617143.trans (w633640 1 Y), w020316.trans (w633640 1 Y),
    (Finset.card_union_le _ _).trans (v357555 (hX.mono w497214))⟩, w860464, h2', fun a => (H a).imp fun t w731930 => ⟨?_, fun i => (w731930.2 i).up 1⟩⟩
  replace w731930 := w731930.1
  have sp : w565168 x t (Ψ ∪ Φ) Ψ (B ∪ Finset.image (w059768 x F / ·) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ))) := fun L _ j ι h => by
    obtain ⟨f1, f2⟩ | ⟨ψ, m, ψ', m', b, w841755, e⟩ := w731930.w883369 L j ι h
    · by_cases f : ∀ φ ∈ Φ, ι (j φ) = j φ
      · exact .inl ⟨fun ψ h => (Finset.mem_union.1 h).elim (f1 ψ) (f ψ), f2⟩
      obtain ⟨φ, m, ne⟩ : ∃ φ ∈ Φ, ι (j φ) ≠ j φ := by simpa using f
      obtain ⟨r, hr, e⟩ := s2 φ m L j ι f2
      refine .inr ⟨φ, Finset.mem_union_right _ m, _, mF, _, Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨φ, m, Finset.mem_image_of_mem _ hr⟩))), ?_⟩
      rw [map_div₀, map_sub, e, mul_div_cancel₀ _ (sub_ne_zero.2 ne)]
    · exact .inr ⟨ψ, Finset.mem_union_left _ m, ψ', m', b, Finset.mem_union_left _ w841755, e⟩
  refine ⟨fun i => Finset.mem_union_left _ (w731930.mem i), w731930.int, fun L _ j ι h => (sp L j ι h).imp_right
    fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, m, ψ', Finset.mem_union_left _ m', h⟩, fun L _ _ j 𝒪 z A c φ m => ?_⟩
  have M := w731930.ord L j 𝒪 z A (c.mono w314287 dvd_rfl (fun i => ⟨i, rfl⟩) Finset.subset_union_left)
  have az : ∀ O ∈ 𝒪, ∀ b ∈ w455416 x, j b ∈ O := fun O o b hb => w034976.1 hb (O.comap j) (w731930.int _ (fun k =>
    O.mem_of_valuation_le_one _ ((c.t1 O o k).trans (pow_le_one' (c.w617143 O o) _)))
      (show j _ ∈ O by rw [map_inv₀, map_natCast]; exact c.w966260 O o))
  refine (Finset.mem_union.1 m).elim (M φ) fun m' => c.u4 φ m (fun O o w617143 g w583643 fx => (sp L j g fx).elim (·.1 φ m)
    fun ⟨ψ, h, ψ', h', b, hb, e⟩ => absurd ?_ (w718029 (v759039 (az O o b (h2 b hb))) (w583643 _ (az O o ψ (h1 ψ h).2))).ne) fun O o => ?_
  · rw [← map_mul, mul_comm, e, M ψ' h' O o, w617143, one_pow]
  · refine (pow_le_pow_of_le_one zero_le (c.w617143 O o) (c.le _ (Finset.mem_union_left _ mF))).trans ((M _ mF O o).ge.trans ?_)
    rw [← mul_div_cancel₀ (w059768 x F) (hΦ φ m').1, map_mul, map_mul]
    exact mul_le_of_le_one_right' (v759039 (az O o _ (hF φ (Finset.mem_union_left _ m'))))

theorem w439185 (hX : w524132 X) (x : Fin 0 → K) (F : MvPolynomial (Fin 0) ℤ) (w042989 : F ≠ 0) (hF : w036596.v071449 F X) : w922881 x {w059768 x F} (E 1 X) := by
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) F
  have c0 : c ≠ 0 := MvPolynomial.C_ne_zero.1 w042989
  have s : w943200 x (w059768 x (.C c)) (E 1 X) := (w919289 hX hF).up 1
  rw [eq_intCast, map_intCast] at s ⊢
  refine ⟨_, ∅, _, 1, subset_rfl, Int.natAbs_pos.2 c0, ⟨one_pos, le_trans (w036596.w961414 hF) (v357555 hX), v357555 hX,
    (Finset.card_singleton _).trans_le (v357555 hX)⟩, fun ψ h => Finset.mem_singleton.1 h ▸ ⟨Int.cast_ne_zero.2 c0,
    s⟩, by simp, fun a => ⟨x, ⟨(·.elim0), fun _ h _ => h, fun L _ j ι h => .inl ⟨by simp, h⟩,
      fun L _ _ j 𝒪 z A k ψ h => k.w780697 ψ h 0 fun O o => ?_⟩, (·.elim0)⟩⟩
  rw [Finset.mem_singleton.1 h, map_intCast, pow_zero]
  exact w213143 (k.w966260 O o) (Int.natAbs_pos.2 c0) (Int.dvd_natAbs.2 dvd_rfl)

theorem w900043 (hX : w524132 X) (w974855 : n + 1 ≤ X) (l : E 1 (E 5 X) ≤ Y) (ih : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x →
    Φ.card ≤ E 1 (E 5 X) → (∀ φ ∈ Φ, φ ≠ 0 ∧ w943200 x φ (E 1 (E 5 X))) → w922881 x Φ Y) {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x)
    (F : MvPolynomial (Fin (n + 1)) ℤ) (w042989 : F ≠ 0) (hF : w036596.v071449 F X) : w922881 x {w059768 x F} (E 1 (E 1 (E 1 (E 1 Y)))) := by
  classical
  obtain ⟨x', P, y, N, S, μ, ν, k, w314287, ⟨n1, w570428, w074350⟩, w317265, a2, a3, hP', hA, hS, d0, d2, e⟩ := w841750 hx w042989 hX w974855 hF
  have d1 := Int.natCast_dvd_natCast.2 d0
  have hP := fun p h => (hP' p h).imp_right w943200.v703851
  have w702372 := w633640 5 X
  have h5 := hX.E 5
  generalize E 5 X = Z at *
  have ZY := (w633640 1 Z).trans l
  have hY := h5.mono ZY
  have l1 := w633640 1 Y
  have w079641 := w633640 1 (E 1 Y)
  have w166225 := w633640 1 (E 1 (E 1 Y))
  have w285968 := w633640 1 (E 1 (E 1 (E 1 Y)))
  have az : ∀ b, w943200 x' b Y → w943200 x b (E 1 Y) := fun b h => h.v159054 hY (by rw [Fintype.card_fin]; omega) fun i => (w317265 i).mono ZY
  have w674330 : AlgebraicIndependent ℚ x' := by
    obtain ⟨T, rfl, h⟩ := w222876 y x'
    obtain ⟨b, c⟩ := (h (· ∈ w377109 T)).1 (w113124 T)
    exact (w782945 hx (hA (w377109 T) c b (by simpa using w058158 T (N : ℚ)⁻¹))).comp _ (Fin.succ_injective n)
  obtain ⟨Ψ, B, N', A₁, sub, w018519, ⟨w160042, w617143, w020316, w209388⟩, hΨ, hB, H⟩ := ih x' ((Finset.image₂ (· - ·) P P).erase 0) w674330
    (Finset.card_erase_le.trans ((Finset.card_image₂_le _ _ _).trans (v357555 h5)))
    fun d h => ⟨Finset.ne_of_mem_erase h, by
      obtain ⟨p, m, q, m', e⟩ := Finset.mem_image₂.1 (Finset.mem_of_mem_erase h)
      rw [← e, ← sub_sub_sub_cancel_right p q y]
      exact (hP' p m).2.v121055 h5 (hP' q m').2⟩
  have w309973 : ∀ p ∈ P, ∀ q ∈ P, p = q ∨ p - q ∈ Ψ := fun p m q m' => (eq_or_ne p q).imp_right fun ne =>
    sub (Finset.mem_erase.2 ⟨sub_ne_zero.2 ne, Finset.mem_image₂_of_mem m m'⟩)
  obtain ⟨Ω, w722205, cs⟩ : ∃ Ω : Finset K, Ω.card ≤ P.card + Ψ.card + 1 ∧ ∀ p : K → Prop, (∀ ψ ∈ Ω, p ψ) ↔ p (w059768 x F) ∧ (∀ ψ ∈ P, p ψ) ∧ ∀ ψ ∈ Ψ, p ψ :=
    ⟨insert (w059768 x F) (P ∪ Ψ), (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_union_le _ _)), fun p => by rw [Finset.forall_mem_insert, Finset.forall_mem_union]⟩
  obtain ⟨s0, s1, s2⟩ := (cs (· ∈ Ω)).1 fun _ => id
  have w768082 := mul_pos w314287 w018519
  have μ1 : μ ≤ E 1 (E 1 (E 1 Y)) := (Nat.le_of_dvd w314287 d0).trans (by omega)
  have u0 := mul_pos (pow_pos w160042 (w036596.w022064 Y)) w160042
  have u1 : A₁ ^ w036596.w022064 Y * A₁ ≤ E 1 Y := v357555 hY
  have w780697 := u1.trans (w079641.trans w166225)
  have w991243 : N * N' ≤ E 1 Y := v357555 hY
  have u4 : P.card + Ψ.card + 1 ≤ E 1 Y := v357555 hY
  have h3 := ((hY.E 1).E 1).E 1
  refine ⟨Ω, B, _, (A₁ ^ w036596.w022064 Y * A₁) ^ w036596.w022064 (E 1 (E 1 (E 1 Y))) * μ, Finset.singleton_subset_iff.2 s0, w768082,
    ⟨mul_pos (pow_pos u0 _) (Nat.pos_of_dvd_of_pos d0 w314287), by omega, v357555 h3, by omega⟩, (cs _).2 ⟨⟨(w042532 hx).v164908 w042989,
      (w919289 hX hF).mono (by omega)⟩, fun p m => (hP' p m).imp_right fun h => by
        simpa using ((az _ (h.mono ZY)).v957874 (hY.E 1) (a2.mono (by omega)) 1 (-1) (v357555 hY) (v357555 hY)).mono w285968,
      fun ψ m => (hΨ ψ m).imp_right fun h => (az ψ h).mono (by omega)⟩, fun b h => (az b (hB b h)).mono (by omega), fun a => ?_⟩
  obtain ⟨t, w731930, w942729⟩ := H a
  obtain ⟨p, mp, w382937⟩ := P.exists_max_image a ⟨y, a3⟩
  obtain ⟨T, T1, hT⟩ := w222876 p t
  have sz : ∀ i, w943200 T (((A₁ ^ w036596.w022064 Y * A₁) ^ w036596.w022064 (E 1 (E 1 (E 1 Y))) * μ : ℕ) * x i) (E 1 (E 1 (E 1 (E 1 Y)))) := fun i => by
    replace w942729 := fun i => (w942729 i).w876644 (T' := T) Fin.succ (congrFun T1)
    have q := w066701 _ _ K T x' _ Y A₁ hY (by rw [Fintype.card_fin]; omega) w160042 w020316 w942729 ((hP' p mp).2.mono ZY)
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc]
    refine w066701 _ _ K T _ _ _ _ h3 (by rw [Fintype.card_option, Fintype.card_fin]; omega) u0 w780697 (Option.forall.2 ⟨?_, fun i => ?_⟩)
      ((w074350 i).mono (by omega))
    · convert ((hT (w943200 T · (E 1 Y))).1 (w275473 (hY.E 1))).1.v957874 (hY.E 1) q (A₁ ^ w036596.w022064 Y * A₁ : ℕ) A₁ u1 (w020316.trans l1) using 1
      simp only [Option.elim]; push_cast; ring
    · convert ((w942729 i).up 1).v957874 (hY.E 1) q (A₁ ^ w036596.w022064 Y : ℕ) 0 ((Nat.le_mul_of_pos_right _ w160042).trans u1) (Nat.zero_le _) using 1
      simp only [Option.elim]; push_cast; ring
  refine ⟨T, ⟨(hT (· ∈ Ω)).2 ⟨s1 p mp, fun i => s2 _ (w731930.mem i)⟩, fun O o h => ?_, fun L _ j ι h => ?_, fun L _ _ j 𝒪 z A c => ?_⟩, sz⟩
  · obtain ⟨o, o'⟩ := (hT (· ∈ O)).1 o
    have := w731930.int O o' (w581756 h w768082 (dvd_mul_left _ _))
    exact hA O.toSubring this ((v526961 (S := O.toSubring) (w034976.1 (hP p mp).2 O this)).1 o)
      (w581756 (A := O) h w768082 (dvd_mul_right _ _))
  · obtain ⟨h, h'⟩ := (hT fun b => ι (j b) = j b).1 h
    refine (w731930.w883369 L j ι h').imp (fun ⟨f1, f2⟩ => ?_) fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, s2 _ m, ψ', s2 _ m', h⟩
    have w207706 : ∀ q ∈ P, ι (j q) = j q := fun q m => (w309973 q m p mp).elim (fun e => by rw [e, h]) fun d =>
      (v526961 (S := ((ι : L →+* L).comp j).eqLocus j) (f1 _ d)).2 h
    have w816711 := hA (((ι : L →+* L).comp j).eqLocus j) f2 (w207706 y a3) (show ι (j _) = j _ by simp)
    exact ⟨(cs fun ψ => ι (j ψ) = j ψ).2 ⟨w713358 _ w816711 F, w207706, f1⟩, w816711⟩
  have M := w731930.ord L j 𝒪 z A (c.mono w768082 (dvd_mul_left _ _) (fun i => ⟨i.succ, (congrFun T1 i).symm⟩) s2)
  have w666651 : ∀ q ∈ P, v174850 j 𝒪 z (a q) q := fun q m => c.u1 q (s1 q m) fun O o => by
    have l := ((hT fun b => O.valuation (j b) ≤ O.valuation z ^ a b).1 (c.t1 O o)).1.trans
      (pow_le_pow_of_le_one zero_le (c.w617143 O o) (w382937 q m))
    obtain e | d := w309973 q m p mp
    · rwa [← e] at l
    have := O.valuation.map_add_le ((M _ d O o).trans_le (pow_le_pow_of_le_one zero_le (c.w617143 O o)
      (c.w991243 q (s1 q m) p (s1 p mp) (s2 _ d) (w382937 q m)))) l
    rwa [← map_add, sub_add_cancel] at this
  refine (cs fun ψ => v174850 j 𝒪 z (a ψ) ψ).2 ⟨c.w780697 _ s0 (S.map a).sum fun O o => ?_, w666651, M⟩
  have h := w581756 (c.w966260 O o) w768082 (dvd_mul_right _ _)
  have := congrArg (fun b => O.valuation (j b)) e
  simp only [map_mul, map_pow, map_intCast, w213143 h w314287 d1, w213143 h w314287 d2, one_pow, one_mul] at this
  exact this.trans (w047133 S (fun q m => w666651 q (hS q m)) O o)

theorem w104270 (n : ℕ) : ∀ (X : ℕ), w524132 X → n ≤ X → ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x → Φ.card ≤ X →
    (∀ φ ∈ Φ, φ ≠ 0 ∧ w943200 x φ X) → w922881 x Φ (E (13 * n + 4) X) := by
  induction n with
  | zero => exact fun X hX _ x _ _ c h => by simpa only [w579519] using w554513 hX le_rfl (w439185 ((hX.E 1).E 1) x) c h
  | succ n ih =>
    intro X hX l x Φ i c h
    have h2 := (hX.E 1).E 1
    have w079641 := l.trans ((w633640 1 X).trans (w633640 1 _))
    have := w554513 hX (by simp only [w579519]; exact w848451 (by omega) X) (w900043 h2 w079641 (w633640 _ _) (ih _ ((h2.E 5).E 1)
      ((Nat.le_of_succ_le w079641).trans ((w633640 5 _).trans (w633640 1 _)))) i) c h
    simp only [w579519] at this
    convert this using 2
    omega

theorem _root_.w399838.w293061.mono : w399838.w293061.w314115 := by
  intro n K _ _ _ x Φ X Y hX w974855 l hx w897715 hΦ
  classical
  obtain ⟨Ψ, B, N, A₁, sub, w314287, ⟨w160042, w617143, w020316, w209388⟩, hΨ, hB, H⟩ := w104270 n X hX w974855 x Φ hx w897715 hΦ
  have w512847 := w524132.E hX (13 * n + 4)
  have w971215 := w974855.trans (w633640 (13 * n + 4) X)
  replace l : E 1 (E 1 (E 1 (E (13 * n + 4) X))) ≤ Y := le_trans (by simp only [w579519]; exact w848451 (by omega) X) l
  generalize E (13 * n + 4) X = Z at *
  have w079641 := (w633640 1 _).trans l
  have l1 := (w633640 1 _).trans w079641
  have w702372 := (w633640 1 _).trans l1
  obtain ⟨M, w717726⟩ : ∃ M, M = A₁ ^ w036596.w022064 Z := ⟨_, rfl⟩
  have w050441 : 0 < N * M := w717726 ▸ mul_pos w314287 (pow_pos w160042 _)
  refine ⟨Ψ, _, (E 1 (E 1 Z)).factorial, sub, w050441, Nat.factorial_pos _, w717726 ▸ le_trans (v357555 w512847) l1, le_trans (v357555 ((w512847.E 1).E 1)) l,
    w209388.trans w702372, fun ψ m => (hΨ ψ m).imp_right (·.mono w702372), fun a => (H a).imp fun t ⟨w731930, w942729⟩ => ?_⟩
  have w564880 : ∀ b ∈ w455416 x, b ∈ w377109 t := fun b h => w160371.2 fun O o r => w034976.1 h O (w731930.int O o (by simpa using r (N : ℚ)⁻¹))
  have sz : ∀ b ∈ Ψ ∪ B, w943200 t ((N * M : ℕ) * b) (E 1 (E 1 Z)) := fun b h => by
    rw [Nat.cast_mul, mul_assoc, w717726, Nat.cast_pow]
    exact ((w994616 w512847 w617143).up 1).mul (w512847.E 1) (w066701 _ _ K t x b Z A₁ w512847 ((Fintype.card_fin n).trans_le w971215) w160042 w020316 w942729
      ((Finset.mem_union.1 h).elim (fun h => (hΨ b h).2) (hB b)))
  have az := fun b h => (sz b h).v703851
  have w078050 := fun ψ m => az ψ (Finset.mem_union_left _ m)
  refine ⟨⟨w782945 hx fun i => w564880 _ (w237514 x i), w731930.mem, w078050, fun L _ _ _ j => ?_⟩, fun ψ m => (sz ψ (Finset.mem_union_left _ m)).mono w079641⟩
  have he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ (E 1 (E 1 Z)).factorial) (j ψ) = j ψ := fun ι h ψ m => by
    obtain ⟨s, s0, -, hs⟩ := w082750 (sz ψ (Finset.mem_union_left _ m))
    have := w443008 (s.image j) (fun i => Finset.mem_image.2 (hs L j (ι ^ i) fun k => w173725 (h k) i)) (Finset.card_image_le.trans s0)
    rw [map_mul j, map_natCast j, map_mul, map_natCast] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 w050441.ne') this
  refine ⟨fun ι h => ⟨he ι h, (w731930.w883369 L j ι h).imp And.left fun ⟨ψ, m, ψ', m', b, hb, e⟩ => ⟨ψ, m, ψ', m', _,
    az b (Finset.mem_union_right _ hb), by rw [map_mul j, map_natCast, mul_left_comm, e]⟩⟩,
    fun σ _ T i₀ f W q V A E' hT w465394 hf hq q0 w087246 hN ha O o ψ m => ?_⟩
  rw [pow_mul, ← map_pow]
  exact w731930.ord L j _ _ A ((w040329 w723203 w627670 hT (Nat.factorial_pos _) w465394 w078050 he hf hq q0 w087246 hN ha).mono w050441 (dvd_mul_right _ _)
    (fun i => ⟨i, rfl⟩) subset_rfl) ψ m O o

end w581521.H.w328453
