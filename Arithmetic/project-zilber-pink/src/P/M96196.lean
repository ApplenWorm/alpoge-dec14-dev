import P.M13999

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.U
open Matrix w581521.L
open W (w093127 w039537 w921278 w739545 w409063 w056596 w467740 v699051)
open N.A (w553413 w111766 w559729 Dual w103826 w117227 w779923 w448819 w030276 w112414 w973318 w857025)
open N.w931005 (w374330 v401834 w790841 w271337 w128473 w094945)
open scoped N.w931005
variable {n : ℕ} {D : w063846} {x u : w295602 D.n ℝ} {P : w473129 D.n} {T : ℝ}

theorem w752821 (a b : w295602 n ℤ) : ((a ⬝ᵥ b : ℤ) : ℝ) = w283547 a ⬝ᵥ w283547 b := by simp [dotProduct]
theorem row {F : w295602 D.n ℝ →ₗ[ℝ] ℝ} {r : w295602 D.n ℤ} (h : ∀ j, F (w007793 P j) = r j) (c : w295602 D.n ℝ) : w283547 r ⬝ᵥ c = F (w656176 ℝ P *ᵥ c) := by
  simp only [w137100, map_sum, map_smul, h, dotProduct, w660928, smul_eq_mul, mul_comm]
theorem w079781 (m : x ∈ D.X) {ι : Type} [Fintype ι] {v : ι → w295602 D.n ℝ} {A : ℝ} (h : ∀ j, 𝐐[D, x] (v j) (v j) ≤ A)
    (k : u ∈ Submodule.span ℝ (Set.range v)) : ∃ c : ι → ℤ,
      𝐐[D, x] (∑ j, (c j : ℝ) • v j - u) (∑ j, (c j : ℝ) • v j - u) ≤ Fintype.card ι ^ 2 * A := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 k
  refine ⟨fun j => ⌊t j⌋, ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine (w130284 m).w647654 fun j _ => ?_
  rw [← sub_smul, w857025]
  exact (mul_le_of_le_one_left ((w130284 m).w374192 _) (by nlinarith [Int.floor_le (t j), Int.lt_floor_add_one (t j)])).trans (h j)
theorem w676976.w091031 (s : w676976 D x P T) (h : 𝐐[D, x] u u ≤ T) (i : Fin D.n) {m : ℤ} (e : w374330 D (w007793 P i) u = m) : |m| ≤ ⌈T⌉₊ := by
  have k := abs_le.2 (abs_le_of_sq_le_sq' (((w130284 s.1).w433707 _ _).trans (w052607 s.2.1 (s.v122109 i) (h.trans_eq (pow_one T).symm)
    ((w130284 s.1).w374192 _))) (by linarith [s.2.1]))
  rw [e] at k
  exact_mod_cast k.trans (Nat.le_ceil T)

variable (D) in
def w943703 (x : w295602 D.n ℝ) (B : ℝ) {ι : Type} (A : ι → w295602 D.n ℝ →ₗ[ℝ] w295602 D.n ℝ) (v : Fin D.n → w295602 D.n ℝ) : Prop :=
  (∀ j, v j ∈ w061356 D.n ∧ 𝐐[D, x] (v j) (v j) ≤ B ∧ ∀ a, A a (v j) = 0) ∧
  (∀ u, (∀ a, A a u = 0) → u ∈ Submodule.span ℝ (Set.range v)) ∧ ((∀ u, (∀ a, A a u = 0) → w374330 D u u = 0 → u = 0) →
    ∃ N : ℕ, 0 < N ∧ N ≤ B ∧ ∀ a : w295602 D.n ℤ, ∃ b : w295602 D.n ℤ, (∀ i, A i (w283547 b) = 0) ∧
      ∀ u, (∀ i, A i u = 0) → w374330 D ((N : ℝ) • w283547 a - w283547 b) u = 0)

theorem w951576 (z : w047011) (n : ℕ) : ∃ c : ℕ, ∀ (D : w063846) x P (T : ℝ) (ι : Type) (A : ι → w295602 D.n ℝ →ₗ[ℝ] w295602 D.n ℝ), D.n ≤ n → w676976 D x P T →
    (∀ a i, A a (w007793 P i) ∈ w061356 D.n ∧ 𝐐[D, x] (A a (w007793 P i)) (A a (w007793 P i)) ≤ T) → ∃ v, w943703 D x (T ^ c) A v := by
  choose c z using z
  obtain ⟨c', hc⟩ := ((Set.finite_Iic n).image c).bddAbove
  refine ⟨n + n + (3 * c' + 3 * c' + 1), fun D x P T ι A l s h => ?_⟩
  have t := s.2.1
  have C := w130284 s.1
  have b : (⌈T⌉₊ + 2 : ℝ) ^ c D.n ≤ T ^ (3 * c') := (pow_le_pow_left₀ (by positivity) (show _ ≤ T ^ 3 by
    nlinarith [Nat.ceil_lt_add_one (show 0 ≤ T by linarith), pow_le_pow_left₀ zero_le_two t 2]) _).trans
      ((pow_mul T 3 _).ge.trans (w487574 t (Nat.mul_le_mul_left _ (hc ⟨_, l, rfl⟩))))
  choose r hr using fun a i j => w851700 (w386199 (P := P) i) (h a j).1
  choose K hK using fun i j => w851700 (w386199 (P := P) i) (w386199 (P := P) j)
  have w450000 : ∀ c, (∀ q ∈ Set.range (Function.uncurry r), w283547 q ⬝ᵥ c = 0) ↔ ∀ a, A a (w656176 ℝ P *ᵥ c) = 0 := fun c => by
    rw [Set.forall_mem_range, Prod.forall]
    refine forall_congr' fun a => ?_
    simp only [Function.uncurry_apply_pair, fun i => row (F := w374330 D (w007793 P i) ∘ₗ A a) (hr a i) c, LinearMap.comp_apply]
    exact ⟨fun k => C.v253188 (LinearMap.congr_fun ((w007793 P).ext (f₁ := (w374330 D).flip _) (f₂ := 0) k)), fun k i => by rw [k, map_zero]⟩
  have w456038 : ∀ c, (∀ q ∈ Set.range (Function.uncurry r), q ⬝ᵥ c = 0) ↔ ∀ a, A a (w656176 ℝ P *ᵥ w283547 c) = 0 := fun c => by
    simp only [← w450000, ← w752821, Int.cast_eq_zero]
  have w475049 : ∀ a b, a ⬝ᵥ of K *ᵥ b = 0 ↔ w374330 D (w656176 ℝ P *ᵥ w283547 a) (w656176 ℝ P *ᵥ w283547 b) = 0 := fun a b => by
    rw [← Int.cast_eq_zero (α := ℝ), dotProduct_comm, w752821, row (P := P) (r := of K *ᵥ b) (F := (w374330 D).flip (w656176 ℝ P *ᵥ w283547 b)) fun i =>
      (row (hK i) _).symm.trans (w752821 _ _).symm, LinearMap.flip_apply]
  have e : ∀ u, w656176 ℝ P *ᵥ w656176 ℝ P⁻¹ *ᵥ u = u := fun u => by rw [mulVec_mulVec, (w619373 P).1, one_mulVec]
  have e' : ∀ u, w656176 ℝ P⁻¹ *ᵥ w656176 ℝ P *ᵥ u = u := fun u => by rw [mulVec_mulVec, (w619373 P).2, one_mulVec]
  obtain ⟨v, v1, v2, v3⟩ := z D.n ⌈T⌉₊ (Set.range (Function.uncurry r)) (Set.forall_mem_range.2 fun p j =>
    s.w091031 (h p.1 j).2 p.2 (hr p.1 p.2 j))
  have sp : ∀ u, (∀ a, A a u = 0) → u ∈ Submodule.span ℝ (Set.range fun j => w656176 ℝ P *ᵥ w283547 (v j)) := fun u k => by
    obtain ⟨t, q⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (v2 (w656176 ℝ P⁻¹ *ᵥ u) ((w450000 _).2 (by rwa [e])))
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨t, by simpa only [e, mulVec_sum, mulVec_smul] using congrArg (w656176 ℝ P *ᵥ ·) q⟩
  have or : ∀ w, (∀ j, w ⬝ᵥ of K *ᵥ v j = 0) → ∀ u, (∀ a, A a u = 0) → w374330 D (w656176 ℝ P *ᵥ w283547 w) u = 0 := fun w q u k =>
    (Submodule.span_le (p := LinearMap.ker (w374330 D _))).2 (Set.range_subset_iff.2 fun j => (w475049 _ _).1 (q j)) (sp u k)
  refine ⟨_, fun j => ⟨w243855 _ (w172850 _), (w213170 s.1 (P := P) fun i => w052607 t ?_ (s.v122109 i) (C.w374192 _)).trans
    (w052607 t (w977868 t (Nat.cast_nonneg _) (w548571 l t)) le_rfl (by positivity)), (w456038 _).1 (v1 j).2⟩, sp, fun nd => ?_⟩
  · rw [w012618, e', w660928, ← sq_abs]
    exact w977868 t (abs_nonneg _) (le_trans (by exact_mod_cast (v1 j).1 i) b)
  obtain ⟨N, n0, n1, q⟩ := v3 (of K) (fun i j => s.w091031 (s.2.2 j) i (hK i j)) (Matrix.ext fun i j => Int.cast_injective (α := ℝ)
    ((hK j i).symm.trans ((C.symm _ _).trans (hK i j)))) fun w a o => w189024 (by
      rw [← e' (w283547 w), nd _ ((w456038 w).1 a) (or w o _ ((w456038 w).1 a)), mulVec_zero]
      exact (map_zero (w059000 _)).symm)
  refine ⟨N, n0, le_trans (by exact_mod_cast n1) (b.trans (w487574 t (by omega))), fun a => ?_⟩
  obtain ⟨b, w747348, w583709⟩ := q (P⁻¹.1 *ᵥ a)
  refine ⟨P.1 *ᵥ b, by simpa only [w454314] using (w456038 b).1 w747348, fun u k => ?_⟩
  have := or _ w583709 u k
  rwa [show w283547 (N • P⁻¹.1 *ᵥ a - b) = (N : ℝ) • w283547 (P⁻¹.1 *ᵥ a) - w283547 b from funext fun i => by simp, mulVec_sub, mulVec_smul,
    w454314, e, ← w454314] at this

theorem v569334 (z : w047011) (n j : ℕ) : ∃ c : ℕ, ∀ (D : w063846) x P (T : ℝ) (ι : Type) (A : ι → w295602 D.n ℝ →ₗ[ℝ] w295602 D.n ℝ), D.n ≤ n → w676976 D x P T →
    (∀ a i, A a (w007793 P i) ∈ w061356 D.n ∧ 𝐐[D, x] (A a (w007793 P i)) (A a (w007793 P i)) ≤ T ^ (j + 1)) → ∃ v, w943703 D x (T ^ c) A v :=
  let ⟨c, h⟩ := w951576 z n
  ⟨(j + 1) * c, fun D x P T ι A l s k => pow_mul T _ c ▸ h D x P _ ι A l
    (s.mono (le_self_pow₀ (by linarith [s.2.1]) j.succ_ne_zero)) k⟩

theorem w573453 {B B' : ℝ} {w x' : w295602 D.n ℝ} {c v : Fin D.n → w295602 D.n ℝ} (m : x' ∈ D.X) (w456038 : w943703 D x B (fun _ : Unit => N.A.ad w) c)
    (w475049 : w943703 D x B' (fun j => N.A.ad (c j)) v) (e : ⁅w, x'⁆ = 0) (h : ∀ u : w295602 D.n ℝ, ⁅w, u⁆ = 0 → ⁅x', u⁆ = 0) :
    D.sd x' = 0 ∧ ∃ N : ℕ, N ≤ B' ∧ D.w632472 x' N := by
  have C := w130284 m
  obtain ⟨S, hS⟩ : ∃ S : Submodule ℝ (w295602 D.n ℝ), ∀ u, u ∈ S ↔ ∀ j, N.A.ad (c j) u = 0 :=
    ⟨⨅ j, LinearMap.ker (N.A.ad (c j)), fun u => by simp only [Submodule.mem_iInf, LinearMap.mem_ker]⟩
  have sk : ∀ {a b : w295602 D.n ℝ}, ⁅a, b⁆ = 0 → ⁅b, a⁆ = 0 := fun q => by rw [← lie_skew, q, neg_zero]
  have a1 : ∀ u ∈ S, ∀ u' : w295602 D.n ℝ, ⁅w, u'⁆ = 0 → ⁅u, u'⁆ = 0 := fun u a u' b =>
    (Submodule.span_le (p := LinearMap.ker (N.A.ad u))).2 (Set.range_subset_iff.2 fun j => sk ((hS u).1 a j)) (w456038.2.1 u' fun _ => b)
  have a2 : ∀ a ∈ N.w931005.w582664 S, ∀ b ∈ N.w931005.w582664 S, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => funext fun i => Rat.cast_eq_zero.1
    (congrFun ((w412362 a b).symm.trans (a1 _ p _ (sk (a1 _ q w (lie_self w))))) i)
  have a3 : D.w668408 (N.w931005.w582664 S) x' := ⟨m, fun a p b q => a2 a p b q ▸ zero_mem _, Submodule.span_le.2 (Set.range_subset_iff.2 fun j => by
    obtain ⟨⟨a, r⟩, -, q⟩ := w475049.1 j
    rw [← r] at q ⊢
    exact w663332 ((hS _).2 q)) (w475049.2.1 x' fun j => sk (h _ ((w456038.1 j).2.2 ())))⟩
  obtain ⟨N, n0, n1, q⟩ := w475049.2.2 fun u a b => C.w562895 (by
    rw [w111766.w128473, (w530703 D).w456816, sk (a1 u ((hS u).2 a) _ e), lie_zero, smul_zero, add_zero, b, neg_zero])
  refine ⟨?_, N, n1, _, a3, fun a p b q => a2 a p b q ▸ zero_mem _, n0, fun a => (q a).imp fun b r => ⟨(hS _).2 r.1, fun u p => ?_⟩⟩
  · rw [w063846.sd, w063846.w457948, Submodule.finrank_eq_zero.2 (le_bot_iff.1 fun u a => ?_)]
    have := w769347 m a.2
    rw [show ad D.L ℝ x' *ᵥ u = 0 from sk (a1 u (w934931.2 (fun _ p => (sInf_le a3.2 : D.v804134 x' ≤ _) p) a.1) _ e), mulVec_zero] at this
    exact neg_eq_zero.1 this.symm
  · have := r.2 _ ((hS _).1 p)
    rw [show (N : ℝ) • w283547 a - w283547 b = w729349 ((N : ℚ) • w684624 a - w684624 b) from funext fun i => by simp [w729349, w684624]] at this
    exact Rat.cast_eq_zero.1 ((v286093.w330584 _ _).symm.trans this)

theorem w442782 (w : w264673) (z : w047011) (Z : w288750) : w797037 := fun n => by
  obtain ⟨c, w⟩ := w848862 w n
  obtain ⟨ζ, -, Z⟩ := Z n
  obtain ⟨c1, w617143⟩ := v569334 z n 4
  obtain ⟨c2, w020316⟩ := v569334 z n (2 + (ζ + (n + n + c1)) + (2 + (ζ + (n + n + c1))) + n + 1 + 1)
  obtain ⟨w915672, w209388⟩ := v569334 z n c2
  refine ⟨c * (n + 4 + w915672), fun D X l s d B α x w858269 h k => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  obtain ⟨P, S⟩ := w B x k
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have w747348 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 w858269
  have tb : (B : ℝ) ≤ ((X + B + 2) ^ c) ^ 1 := by
    linarith [pow_one ((X + B + 2 : ℝ) ^ c), le_self_pow₀ (show (1 : ℝ) ≤ X + B + 2 by linarith) c0.ne']
  have fin : ((X + B + 2 : ℝ) ^ c) ^ (n + 4 + w915672) = ((X + B + 2) ^ (c * (n + 4 + w915672)) : ℕ) := by rw [← pow_mul]; norm_cast
  generalize (X + B + 2 : ℝ) ^ c = T at S tb fin
  have t := S.2.1
  have C := w130284 S.1
  choose q q0 w087246 w807418 using fun i => (h i).2.1
  have r := fun i => w873925 (h i).1
  have e : ∀ i, w093127 (α i) *ᵥ x = x := fun i => (h i).2.2
  have fx : ∀ i u, ((q i : ℝ) • ((w093127 (α i)).mulVecLin - LinearMap.id) : w295602 D.n ℝ →ₗ[ℝ] w295602 D.n ℝ) u = 0 ↔ w093127 (α i) *ᵥ u = u := fun i u => by
    show (q i : ℝ) • (w093127 (α i) *ᵥ u - u) = 0 ↔ _
    rw [smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (q0 i).ne'), sub_eq_zero]
  obtain ⟨v, v1, v2, -⟩ := w617143 D x P T _ (fun i => (q i : ℝ) • ((w093127 (α i)).mulVecLin - LinearMap.id)) l S fun i j => by
    show (q i : ℝ) • (w093127 (α i) *ᵥ w007793 P j - w007793 P j) ∈ _ ∧ 𝐐[D, x] ((q i : ℝ) • (w093127 (α i) *ᵥ w007793 P j - w007793 P j)) ((q i : ℝ) • _) ≤ _
    have := w187285 (r i).1 x (w007793 P j) (w007793 P j)
    have a := w533347 t (S.v122109 j) (S.v122109 j)
    rw [e] at this
    exact ⟨smul_sub (q i : ℝ) _ (w007793 P j) ▸ sub_mem (w627196 (w807418 i) (w386199 j)) (w675554 ⟨q i, rfl⟩ (w386199 j)), (w857025 _ _).trans_le
      ((w052607 t (w977868 t (q i).cast_nonneg ((Nat.cast_le.2 (w087246 i)).trans tb)) ((C.w011492 _ _).trans
        (by linarith [w533347 t a a] : _ ≤ T ^ (1 + 1 + 1))) (C.w374192 _)).trans (w487574 t (by omega)))⟩
  simp only [fx] at v1 v2
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 + (ζ + (n + n + c1)) := ⟨_, rfl⟩
  rw [← hρ] at w020316
  obtain ⟨μ, a1⟩ := w079781 S.1 (fun j => (v1 j).2.1) (Submodule.smul_mem _ (T ^ ρ) (v2 x e))
  have w247127 : ∑ j, (μ j : ℝ) • v j ∈ w061356 D.n := sum_mem fun j _ => w675554 ⟨_, rfl⟩ (v1 j).1
  have w187560 : ∀ i, w093127 (α i) *ᵥ ∑ j, (μ j : ℝ) • v j = ∑ j, (μ j : ℝ) • v j := fun i => by
    simp only [mulVec_sum, mulVec_smul, fun j => (v1 j).2.2 i]
  generalize ∑ j, (μ j : ℝ) • v j = u at a1 w247127 w187560
  have p : 0 < T ^ ρ := pow_pos (by linarith) _
  have w351761 := (w544884 (w915505 S.1)).trans (w548571 l t)
  rw [Fintype.card_fin] at a1
  replace a1 := a1.trans (w052607 t (w977868 t (Nat.cast_nonneg _) (w548571 l t)) le_rfl (by positivity))
  have a2 : ζ * v974390 D x ((T ^ ρ)⁻¹ • u) ≤ (1 / B) ^ 2 := by
    rw [v974390, w564210, show (T ^ ρ)⁻¹ • u - x = (T ^ ρ)⁻¹ • (u - T ^ ρ • x) by rw [smul_sub, inv_smul_smul₀ p.ne'], w857025, one_div,
      inv_pow, inv_pow, mul_left_comm, inv_mul_le_iff₀ (pow_pos p 2), le_mul_inv_iff₀ (by positivity), mul_comm, ← pow_mul]
    exact (w052607 t (w977868 t B.cast_nonneg tb) (w052607 t (w548571 le_rfl t) a1 (C.w374192 _)) (mul_nonneg ζ.cast_nonneg (C.w374192 _))).trans
      (w487574 t (by omega))
  have a3 : (1 / B : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 w747348)
  obtain ⟨x', m, d1, d2, d3⟩ := Z D l x S.1 _ (a2.trans a3)
  simp only [w758509, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero p.ne')] at d2 d3
  replace d1 := d1.trans a2
  have e0 : ⁅u, x'⁆ = 0 := (d2 x' m).2 rfl
  have w560602 : 𝐐[D, x] u u ≤ T ^ (ρ + ρ + n + 1 + 1) := by
    have := C.w639026 (u - T ^ ρ • x) (T ^ ρ • x)
    have a := w533347 t (a1.trans (w487574 t (by omega))) (w052607 t (w977868 t p.le le_rfl) w351761 (C.w374192 _))
    rw [sub_add_cancel, w857025] at this
    linarith [w533347 t a a]
  have w059037 : ∀ u ∈ w061356 D.n, ∀ j, 𝐐[D, x] u u ≤ T ^ j → ∀ i, N.A.ad u (w007793 P i) ∈ w061356 D.n ∧
      𝐐[D, x] (N.A.ad u (w007793 P i)) (N.A.ad u (w007793 P i)) ≤ T ^ (j + 1) := fun u a j b i =>
    ⟨w274503 a (w386199 i), (C.v840495 _ _).trans (w052607 t b (S.v122109 i) (C.w374192 _))⟩
  obtain ⟨γ, g1⟩ := w020316 D x P T Unit (fun _ => N.A.ad u) l S fun _ => w059037 u w247127 _ w560602
  obtain ⟨γ', g2⟩ := w209388 D x P T _ (fun j => N.A.ad (γ j)) l S fun j => w059037 _ (g1.1 j).1 _ (g1.1 j).2.1
  obtain ⟨s0, M, s1, s2⟩ := w573453 m g1 g2 e0 d3
  refine ⟨x', ⟨w676976.w717044 (P := P) ⟨m, t.trans (le_self_pow₀ (by linarith) (by omega)), fun i => (v387518 C x' _).trans
    ((w052607 t (i := n + 3) ?_ (S.v122109 i) (C.w374192 _)).trans (w487574 t (by omega)))⟩ fin.le, s0, M,
      Nat.cast_le.1 (s1.trans ((w487574 t (by omega)).trans fin.le)), s2⟩, ⟨m, d1⟩, fun i => (d2 _ ((r i).2 _ m)).1 ?_⟩
  · have := C.w639026 (x' - x) x
    rw [sub_add_cancel, ← w564210 x (x' - x)] at this
    rw [v974390] at d1
    rw [pow_add]
    nlinarith [w544884 (w915505 S.1), w968726 l t, pow_le_pow_left₀ zero_le_two t 3, D.n.cast_nonneg (α := ℝ)]
  · have := w638486 (r i).1 u x'
    rw [e0, w187560, mulVec_zero] at this
    exact this.symm

theorem w312456 : w867210 := fun _ => w442782

end w581521.w926680.U
