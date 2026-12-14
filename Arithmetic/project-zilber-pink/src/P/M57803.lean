import P.M42457
import P.M24144

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.N.A
open Module Submodule Filter Topology
variable {G : Type} [LieRing G] [LieAlgebra ℝ G] [TopologicalSpace G] [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
  {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y : G}
def v364617 (𝔮 : Submodule ℝ G) (w : G) : Prop := w ∈ 𝔮 ∧ (∀ z ∈ 𝔮, w397177 z (ev w 2)) ∧
  ∀ v, (ad w * (ad w + (2 : ℝ) • 1) * (ad w - 1) * (ad w + 1) * (ad w - (2 : ℝ) • 1)) v = 0
omit [TopologicalSpace G] [FiniteDimensional ℝ G] in
theorem w849472 {w : G} (f : ∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) (v : G) :
    (ad w * (ad w + (2 : ℝ) • 1) * (ad w - 1) * (ad w + 1) * (ad w - (2 : ℝ) • 1)) v = 0 :=
  f (LinearMap.ker _) (fun c x a b => by
    simp only [LinearMap.mem_ker, End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, End.one_apply,
      LieAlgebra.ad_apply, lie_smul, lie_sub, lie_add, b]
    linear_combination (norm := module) a • x) trivial
namespace v441415
variable (M : v441415 κ θ ex X p T)
include M
variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] {ι : Type} [Fintype ι] (bs : Basis ι ℝ G) (𝒰 : Ultrafilter G)
  {χ : G → Option ι → ℝ} {c C' : ℝ} (c0 : 0 < c) (h0 : ∀ y, χ y none = 1) {S : Submodule ℝ G} {z : G}
  (sub : ∀ u ∈ S, w397177 u S) (w831843 : w397177 z S) (red : ∀ᶠ y in (𝒰 : Filter G), y ∈ X ∧ y - z ∈ S ∧ ((∀ i, 0 < χ y i) ∧
    (∀ i, c * w553413 κ (θ y) (bs i) (bs i) ≤ χ y (some i)) ∧ ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ w553413 κ (θ y) x x) ∧
    ∀ v (t ν : ℝ), 0 < t → w553413 κ (θ y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → w553413 κ (θ y) (bs i) v = 0) →
      ∀ i, bs.repr v i ^ 2 ≤ C' * ν * t)
include c0 h0 sub w831843 red

variable [T2Space G]
theorem main' {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : w816339 ρ φ₁) (w773159 : ∀ φ x i, bs.repr x i = 0 → bs.repr (ρ φ x) i = 0) :
    ∃ (x₀ E w : G) (r : ℕ) (U : ℕ → Submodule ℝ G) (s : ℕ → G) (O : ℕ → Set G) (B : ℝ), x₀ ∈ X ∧ x₀ - z ∈ S ∧
      w279396 (θ x₀) x₀ E w ∧
      (∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) ∧
      Monotone U ∧ U 0 = ⊥ ∧ U r = ev w 2 ∧ (∃ a, v364617 (w103826 bs a 0) w ∧ ∀ k, w283858 ρ (U k) ∧ ∃ w', U k = ev w' 2 ∧ v364617 (w103826 bs a 0) w') ∧ (∀ k < r, s k ∈ U (k + 1) ⊓ S ∧ s k ∉ U k ∧ O k ∈ 𝓝 (s k) ∧
        ∀ N ∈ U (k + 1), ∀ a : ℝ, 0 < a → a • N ∈ O k → N ∈ v458626 κ (θ x₀) x₀ w 0) ∧
      (∀ x ∈ X, ∀ N ∈ v458626 κ (θ x₀) x₀ w 0, ∃ y', T N x y' ∧ w553413 κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ B) ∧
      ∀ (m : ℕ) (k : Fin m → ℕ) (c : Fin m → G →ₗ[ℝ] ℝ), (∀ j, k j < r ∧ 0 < c j (s (k j)) ∧ ∀ v ∈ U (k j) ⊓ S, c j v = 0) →
        ∀ R : ℝ, ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter G), ∃ x ∈ O, x ∈ X ∧ x - z ∈ S ∧ ∃ Y ∈ U r ⊓ S, (∀ j, R ≤ c j Y) ∧ T Y x y := by
  obtain ⟨a, ψ, x, x₀, m0, F, D, lim, a0, add, w278090, w086941, w381701⟩ := M.w038768 bs 𝒰 c0 h0 sub w831843 red
  have P := M.w646030 x₀ m0
  obtain ⟨r, e, b, w855738, O, E, w464246, hb, e0, id⟩ := M.v761929 R F D (fun b φ v m => w448819.2 fun i n =>
    w448819.1 m i fun k => n (w773159 φ v i k)) m0
  obtain ⟨l1, w079641⟩ := tendsto_nhdsWithin_iff.1 lim
  have z0 : x₀ - z ∈ S := S.closed_of_finiteDimensional.mem_of_tendsto (l1.sub_const z) (w086941.mono fun _ => And.left)
  have w459056 := w381701 x₀ m0 z0 r b e w464246 (fun i => ⟨(hb i).1, (hb i).2.2⟩) e0
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → Finset (Fin r), ∀ k i, i ∈ σ k ↔ i.1 < k :=
    ⟨fun k => Finset.univ.filter fun i => i.1 < k, by simp⟩
  replace id := fun k => id (σ k) fun i u j v => ((hσ k i).1 u).trans_le (le_of_not_gt fun n => v ((hσ k j).2 n))
  have w881442 := fun k => O.w881442 P E (σ k)
  have w097175 : Monotone fun k => ev (w196953.v460018 e (θ x₀ ∘ e) (σ k)) 2 := fun k k' h =>
    E.mono fun i u => (hσ k' i).2 (((hσ k i).1 u).trans_le h)
  have w094317 : ∀ k i, e i ∈ ev (w196953.v460018 e (θ x₀ ∘ e) (σ k)) 2 ↔ i.1 < k := fun k i => by
    rw [w484307, O.w562020, (smul_left_injective ℝ (hb i).2.1).eq_iff, ← hσ]
    simp
  have sU : ∀ k, ∑ i ∈ σ k, e i ∈ ev (w196953.v460018 e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := fun k =>
    ⟨w484307.2 (w881442 k).top, sum_mem fun i _ => w459056 i⟩
  have sk : ∀ k (h : k < r), ∑ i ∈ σ (k + 1), e i = e ⟨k, h⟩ + ∑ i ∈ σ k, e i := fun k h => by
    rw [← Finset.sum_insert (by simp [hσ])]
    exact Finset.sum_congr (Finset.ext fun i => by simp only [hσ, Finset.mem_insert, Fin.ext_iff]; omega) fun _ _ => rfl
  have ok : ∀ k, v364617 (w103826 bs a 0) (w196953.v460018 e (θ x₀ ∘ e) (σ k)) := fun k => ⟨sum_mem fun i _ => smul_mem _ _
    (add_neg_cancel (b i) ▸ F.w059037 _ _ _ (hb i).2.2.1 _ (hb i).2.2.2), (id k).1, w849472 fun _ => E.w803773 _⟩
  obtain ⟨B, hB⟩ := M.v392561 m0 (w881442 r) F D (id r).1
  refine ⟨x₀, _, _, r, fun k => ev (w196953.v460018 e (θ x₀ ∘ e) (σ k)) 2, fun k => (-2 : ℝ) • ∑ i ∈ σ (k + 1), e i, fun k => _, B, m0,
    z0, w881442 r, fun P => E.w803773 _, w097175, ?_, rfl, ⟨a, ok r, fun k => ⟨(id k).2, _, rfl, ok k⟩⟩, fun k h => ⟨smul_mem _ _ (sU _), fun n => ?_,
      w772639 P two_pos ((w881442 (k + 1)).v791575 P), fun N u t t0 v => ?_⟩, hB, fun m k c hc R O hO => ?_⟩
  · refine eq_bot_iff.2 fun v h => ?_
    rw [w484307, w196953.v460018, Finset.sum_eq_zero fun i u => absurd ((hσ 0 i).1 u) (Nat.not_lt_zero _)] at h
    simpa using h.symm
  · rw [smul_mem_iff _ (by norm_num), sk k h, add_mem_cancel_right (sU k).1, w094317] at n
    exact n.false
  · simpa [t0.ne'] using w796084 (N := fun _ : Unit => t • N) (fun _ => (w881442 (k + 1)).up P (w881442 r) (w097175 h) (v (smul_mem _ _ u)))
      fun _ => (inv_pos.2 t0).le
  obtain ⟨𝓕, n0, t1, t2, w823203⟩ : ∃ 𝓕 : Filter (G × G), 𝓕.NeBot ∧ Tendsto Prod.fst 𝓕 𝒰 ∧ Tendsto Prod.snd 𝓕 (𝓝 0) ∧
      ∀ᶠ q in 𝓕, q.2 ∈ w103826 bs a 0 ∧ x q.1 = ex q.2 x₀ := by
    refine ⟨(𝒰 ×ˢ 𝓝 0) ⊓ 𝓟 {q | q.2 ∈ w103826 bs a 0 ∧ x q.1 = ex q.2 x₀}, frequently_iff_neBot.1 (frequently_iff.2 fun h => ?_),
      tendsto_fst.mono_left inf_le_left, tendsto_snd.mono_left inf_le_left, mem_inf_of_right (mem_principal_self _)⟩
    obtain ⟨s, u, t, v, k⟩ := mem_prod_iff.1 h
    obtain ⟨y, ⟨Z, a1, a2, a3⟩, w560602⟩ := ((lim.eventually ((M.lt _ fun y h => w451289 (M.w646030 y h) F D).1 x₀ m0 t v)).and u).exists
    exact ⟨(y, Z), k ⟨w560602, a2⟩, a1, a3⟩
  rw [← 𝒰.unique t1, eventually_map]
  have w425014 : ∀ i, b i ∈ Set.range a ∧ -b i ∈ Set.range a := fun i => ⟨w759925 P.tow111766 F D _ _ (hb i).2.2 (hb i).2.1,
    w759925 P.tow111766 F D _ _ (w619804 P.tow111766 (hb i).2.2) fun n => (hb i).2.1 (by rw [← P.sq (e i), n, map_zero])⟩
  have w748634 : ∀ᶠ q in 𝓕, ∀ k (i : Fin r), i.1 < k → ex q.2 (e i) ∈ ev (w196953.v460018 e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := by
    filter_upwards [w823203, t1.eventually w086941] with q h1 h2 k i n
    refine ⟨M.w457624 _ _ ((id k).1 _ h1.1) _ ((w094317 k i).2 n), w381701 _ (M.mem q.2 _ m0) (h1.2 ▸ h2.1) r b (fun i => ex q.2 (e i)) w464246
      (fun i => ⟨(hb i).1, M.w428981 (F.w457624 h1.1) (hb i).2.2⟩) ?_ i⟩
    simpa only [map_sub, map_sum, map_add, M.w122547] using M.w428981 (F.w457624 h1.1) e0
  have w874698 := eventually_all.2 fun j => (lead (τ := fun q i => ψ q.1 (b i)) (γ := fun q i => -2 * c j (ex q.2 (e i)))
    (k := ⟨k j, (hc j).1⟩) (by simpa only [(add _).1, sub_zero, Function.comp_def] using (w278090 _ (w425014 _).1 _ ⟨none, a0⟩ (hb _).1).comp t1)
    (fun i h => (w278090 _ (w425014 _).1 _ (w425014 i).1 (w464246 h)).comp t1) (fun i => ((((c j).continuous_of_finiteDimensional.comp
      (M.cont (e i))).tendsto 0).comp t2).const_mul _) (fun i h => w748634.mono fun q u => by
        rw [(hc j).2.2 _ (u _ i h), mul_zero]) (by
      simpa only [sk _ (hc j).1, map_smul, map_add, (hc j).2.2 _ (sU _), add_zero, Function.comp_apply, M.w720762, smul_eq_mul]
        using (hc j).2.1)).eventually_ge_atTop R
  filter_upwards [w823203, w748634, w874698, t1.eventually w086941, t1.eventually (l1.eventually hO), t1.eventually w079641]
    with q h1 h2 h3 ⟨h4, g, g1, g2⟩ h5 w911673
  have k := M.w754151 q.2 _ _ _ (M.w066701 x₀ m0 r e (fun i => Real.exp (ψ q.1 (b i))) w855738 fun i => Real.exp_pos _)
  refine ⟨_, h5, w911673, h4, ex q.2 (∑ i, (-2 * (Real.exp (ψ q.1 (b i)) - 1)) • e i), ?_, fun j => (h3 j).trans_eq ?_, ?_⟩
  · simp only [map_sum, map_smul]
    exact sum_mem fun i _ => smul_mem _ _ (h2 r i i.2)
  · simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1.2] at g1 g2 ⊢
  convert k using 1
  have u0 := g2 _ _ (M.w428981 (F.w457624 h1.1) e0)
  have u1 := fun i => g2 _ _ (M.w428981 (F.w457624 h1.1) (hb i).2.2)
  have w780697 := fun i => g2 _ _ (M.w428981 (F.w457624 h1.1) (w619804 P.tow111766 (hb i).2.2))
  have w875373 : ∀ i, ψ q.1 (-b i) = -ψ q.1 (b i) := fun i => by
    have := (add q.1).2 _ (w425014 i).1 _ (w425014 i).2 ⟨none, by simpa using a0⟩
    rw [add_neg_cancel, (add _).1] at this
    linarith
  simp only [map_sub, map_sum, map_add, map_smul, u1, w780697, w875373, ← g1, (add _).1, Real.exp_zero, one_smul, Real.exp_neg,
    sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at u0 ⊢
  linear_combination (norm := abel) u0
end v441415
end w581521.N.A
namespace w581521.N.w931005
open Matrix Complex Filter Topology w581521.L
open NormedSpace (exp)
def w161820 (D : w063846) (B : ℝ) (Y : w295602 D.n ℝ) : Prop := ∀ x ∈ D.X, ∃ y, D.w062698 (I • v337716 Y) x y ∧ (y + (2 : ℝ)⁻¹ • Y) ⬝ᵥ D.w569409 x *ᵥ (y + (2 : ℝ)⁻¹ • Y) ≤ B
variable {D : w063846} {m : ℕ} {N : Fin m → w295602 D.n ℤ}
theorem w488368 (s2 : w810138.w649985) (P : w473129 D.n) {c : ℝ} (c0 : 0 < c) : ∃ (bs : Module.Basis (Fin D.n) ℝ (w295602 D.n ℝ))
    (χ : w295602 D.n ℝ → Option (Fin D.n) → ℝ) (C : ℝ), (∀ x i, bs.repr x i = (w656176 ℝ P⁻¹ *ᵥ x) i) ∧ (∀ φ x i, bs.repr x i = 0 → bs.repr (w687699 D φ x) i = 0) ∧
    (∀ y, χ y none = 1) ∧ ∀ y, D.v035323 P c y → ((∀ i, 0 < χ y i) ∧
      (∀ i, c * A.w553413 (w374330 D) (v401834 D y) (bs i) (bs i) ≤ χ y (some i)) ∧
      ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ A.w553413 (w374330 D) (v401834 D y) x x) ∧ ∀ v (t ν : ℝ), 0 < t →
        A.w553413 (w374330 D) (v401834 D y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → A.w553413 (w374330 D) (v401834 D y) (bs i) v = 0) →
          ∀ i, bs.repr v i ^ 2 ≤ C * ν * t := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  obtain ⟨bs, w747348, w583709⟩ : ∃ bs : Module.Basis (Fin D.n) ℝ (w295602 D.n ℝ), (∀ x i, bs.repr x i = (w656176 ℝ P⁻¹ *ᵥ x) i) ∧
      ∀ i, bs i = w656176 ℝ P *ᵥ Pi.single i 1 := ⟨.ofEquivFun (toLin'OfInv (w619373 P).1 (w619373 P).2), fun _ _ => rfl,
    fun i => congrFun (Module.Basis.coe_ofEquivFun _) i⟩
  choose! χ hχ using fun y (h : D.v035323 P c y) => h.2
  refine ⟨bs, fun y o => o.elim 1 (χ y), C, w747348, fun φ x i h => ?_, fun _ => rfl, fun y h => ?_⟩
  · have e : w656176 ℝ P⁻¹ = w343542 (w656176 ℚ P⁻¹) := Matrix.ext fun i j => (Rat.cast_intCast _).symm
    rw [w747348, e] at h ⊢
    refine (congrFun ((w506176 _ _).trans (congrArg w729349 (w717446 φ _ x).symm)) i).trans ?_
    rw [w729349, Function.comp_apply, h, map_zero, Rat.cast_zero]
  have w := hχ y h
  have k : ∀ a v, A.w553413 (w374330 D) (v401834 D y) (w656176 ℝ P *ᵥ a) v = a ⬝ᵥ ((w656176 ℝ P)ᵀ * D.w569409 y * w656176 ℝ P) *ᵥ w656176 ℝ P⁻¹ *ᵥ v := fun a v => by
    rw [w128473, mulVec_mulVec, mul_assoc, (w619373 P).1, mul_one, ← vecMul_transpose _ a, ← dotProduct_mulVec, mulVec_mulVec]
  have w456038 := fun v => k (w656176 ℝ P⁻¹ *ᵥ v) v
  simp only [mulVec_mulVec _ (w656176 ℝ P), (w619373 P).1, one_mulVec] at w456038
  simp only [w747348, w583709]
  refine ⟨⟨fun o => o.rec one_pos w.2.1, fun i => le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (le_abs_self _)) c0.le)
    (w.2.2.1 i i), fun x i => le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) ((w.2.2.2 _).trans_eq (w456038 x).symm)⟩,
    fun v t ν t0 a b => hC _ _ _ t ν w t0 ((w456038 v).ge.trans a) fun i u => ?_⟩
  · rw [k, mulVec_mulVec _ (w656176 ℝ P⁻¹), (w619373 P).2, one_mulVec, single_dotProduct, one_mul, mulVec_single_one]
    rfl
  · exact Finset.single_le_sum (f := fun i => χ y i * (w656176 ℝ P⁻¹ *ᵥ x) i ^ 2)
      (fun j _ => mul_nonneg (w.2.1 j).le (sq_nonneg _)) (Finset.mem_univ i)
  · have := b i u
    rwa [k, single_dotProduct, one_mul] at this

theorem w530703 : w271337 D := w293545 w221325 w526682 w712743 w303720.w638194
  (w490972.w840543 w172982 w337615 (w593959.w059429 w172982 w337615) w303720.w638194)
section
variable {x₀ E w : w295602 D.n ℝ} (M : w271337 D) (m0 : x₀ ∈ D.X) (T : A.w279396 (v401834 D x₀) x₀ E w)
include M m0 T
variable (hN : ∀ j, w729349 (w684624 (N j)) ∈ A.ev w 2)
include hN
theorem w493466 (i j k : Fin m) : ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0 := by
  have a : ad D.L ℝ _ *ᵥ _ = 0 := T.w085426 (hN i) (hN j)
  have b := (w823203 M m0 T (hN i) (hN j) (hN k)).1
  rw [w737859, w737859, w737859, ← map_mul, ← map_mul] at b
  rw [w737859, show w729349 (w684624 (N j)) = Int.castRingHom ℝ ∘ N j from funext fun _ => Rat.cast_intCast _] at a
  exact ⟨funext fun p => Int.cast_eq_zero.1 (((Int.castRingHom ℝ).map_mulVec _ _ p).trans (congrFun a p)),
    Matrix.ext fun p q => (Int.cast_eq_zero (α := ℝ)).1 (congrFun (congrFun b p) q)⟩

variable {B : ℝ} (w113447 : ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) → w161820 D B (∑ j, t j • w729349 (w684624 (N j))))
include w113447
theorem pos' (ev : w216394) (z : Fin m → ℂ) (h : ∀ j, 0 ≤ (z j).im) : ∀ x ∈ D.X, ∃ y, D.w062698 (∑ j, z j • fun i => (N j i : ℂ)) x y := by
  intro x hx
  have a : ∑ j, (z j).re • w729349 (w684624 (N j)) ∈ A.ev w 2 := sum_mem fun j _ => Submodule.smul_mem _ _ (hN j)
  have b : ∑ j, (z j).im • w729349 (w684624 (N j)) ∈ A.ev w 2 ∧ _ := ⟨sum_mem fun j _ => Submodule.smul_mem _ _ (hN j), w113447 _ h⟩
  rw [w488112]
  generalize ∑ j, (z j).re • w729349 (w684624 (N j)) = S at a
  generalize ∑ j, (z j).im • w729349 (w684624 (N j)) = Y at b
  obtain ⟨y, k, -⟩ := b.2 x hx
  have c : ad D.L ℂ (v337716 S) *ᵥ v337716 Y = 0 := (w427907 S Y).trans ((congrArg v337716 (T.w085426 a b.1)).trans (map_zero (w228811 _)))
  have e : D.e2 (v337716 S + I • v337716 Y) = D.e2 (v337716 S) * D.e2 (I • v337716 Y) := (congrArg w651116 (w512220 _ _)).trans (w451417
    (sub_eq_zero.1 (by rw [← w343292, mulVec_smul, c, smul_zero, w611040]))
    (by simp only [w758509, Matrix.mul_smul, Matrix.smul_mul, (w823203 M m0 T a b.1 b.1).2, smul_zero])
    (by simp only [w758509, Matrix.mul_smul, (w823203 M m0 T a a b.1).2, smul_zero]))
  have := w601178 (g := D.e2 (I • v337716 Y)) k S
  rw [(ev.2 D).2 S ((pow_three' _).trans (w823203 M m0 T a a a).1), ← e] at this
  exact ⟨_, this⟩

theorem w612395 (w109143 : w781405) (w353001 : w563564) {K : Set (w295602 D.n ℝ)} (cp : IsCompact K ∧ K ⊆ D.X) : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) →
    ∀ x ∈ K, ∀ y, D.w062698 (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B := by
  obtain ⟨c, c0, hc⟩ := w353001 D K cp.2 cp.1
  refine ⟨√(B / c), fun t h x hx y k => (le_abs_self _).trans (Real.abs_le_sqrt ((le_div_iff₀' c0).2 ((hc x hx _).trans ?_)))⟩
  have b : ∑ j, t j • w729349 (w684624 (N j)) ∈ A.ev w 2 ∧ True := ⟨sum_mem fun j _ => Submodule.smul_mem _ _ (hN j), trivial⟩
  obtain ⟨y', k', q⟩ := w113447 t h x (cp.2 hx)
  rw [w174531] at k
  obtain rfl := (((w109143 D).2.2 x (cp.2 hx)).2.2.2 _ y ((w109143 D).1 _ (by
    rw [w758509, smul_pow, pow_three' (ad D.L ℂ _), (w823203 M m0 T b.1 b.1 b.1).2, smul_zero])) k).1 y' k'
  rwa [show (∑ j, (t j / 2) • fun i => (N j i : ℝ)) = (2 : ℝ)⁻¹ • ∑ j, t j • w729349 (w684624 (N j)) from
    funext fun i => by simp [w729349, w684624, Finset.mul_sum, div_eq_inv_mul, mul_assoc]]

end
def w418446 (D : w063846) (w : w295602 D.n ℝ) : Prop := ∃ x₀ ∈ D.X, w964983.G.w279396 D.L x₀ ((2 : ℝ)⁻¹ • w) ∧ ∃ E, A.w279396 (v401834 D x₀) x₀ E w
theorem w027065 (P : w473129 D.n) {c : ℝ} (c0 : 0 < c) (𝒰 : Ultrafilter (w295602 D.n ℝ)) (h : ∀ᶠ y in (𝒰 : Filter _), D.v035323 P c y) :
    ∃ (J : Set (Fin D.n)) (𝔮 : Submodule ℝ (w295602 D.n ℝ)) (m : ℕ) (w : Option (Fin m) → w295602 D.n ℝ) (S : Fin m → w295602 D.n ℝ)
      (C : Set (w295602 D.n ℝ)) (B : ℝ), (∀ x, x ∈ 𝔮 ↔ ∀ i ∈ J, (w656176 ℝ P⁻¹ *ᵥ x) i = 0) ∧ m ≤ D.n ∧ w418446 D (w none) ∧
      (∀ o, A.v364617 𝔮 (w o) ∧ A.ev (w o) 2 ≤ A.ev (w none) 2 ∧ ∃ V, w398963 V = A.ev (w o) 2) ∧
      (∀ j, S j ∈ A.ev (w (some j)) 2 ∧ ∀ᶠ Y in 𝓝 (S j), Y ∈ A.ev (w (some j)) 2 → Y ∈ C) ∧
      (∀ (κ : Type) [Fintype κ] (Y : κ → w295602 D.n ℝ) (t : κ → ℝ), (∀ k, Y k ∈ C) → (∀ k, 0 ≤ t k) → w161820 D B (∑ k, t k • Y k)) ∧
      ∀ᶠ y in (𝒰 : Filter _), ∃ x ∈ D.X, ‖x‖ ≤ B ∧ ∃ t : Fin m → ℝ, (∀ j, 0 ≤ t j) ∧ D.w062698 (I • v337716 (∑ j, t j • S j)) x y := by
  have M : w271337 D := w530703
  obtain ⟨φ, R⟩ := w022064 (D := D)
  obtain ⟨bs, χ, C, w747348, w773159, h0, w293067⟩ := w488368 w810138.w889293 P c0
  obtain ⟨x₀, E, w, r, V, s, O, B, m0, -, T, w337210, w097175, v0, vr, ⟨a, ok, w057762⟩, hs, w113447, fin⟩ := M.main' bs 𝒰 c0 h0 (S := ⊤) (z := 0)
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) (h.mono fun y k => ⟨k.1, trivial, w293067 y k⟩) R w773159
  obtain ⟨p1, p2, -, w182631⟩ := T.v477196 (M.w646030 x₀ m0) rfl w337210
  choose w057762 u u1 w780697 using w057762
  have e := fun k => w058698 (w057762 k)
  obtain ⟨m, N, k, c, a1, a2, a3⟩ := w109881.v439092 _ r (fun k => w582664 (V k)) s (fun k => interior (O k)) (fun _ _ u _ v => w097175 u v)
    (le_bot_iff.1 (w156905.1 ((e 0).le.trans (v0.le.trans bot_le)))) fun i u =>
      ⟨(e _).ge (hs i u).1.1, fun n => (hs i u).2.1 ((e _).le n), interior_mem_nhds.2 (hs i u).2.2.1⟩
  refine ⟨{i | a (some i) < 0}, A.w103826 bs a 0, m, fun o => o.elim w fun j => u (k j + 1), fun j => w729349 (w684624 (N j)), A.v458626 (w374330 D) (v401834 D x₀) x₀ w 0,
    max B (‖x₀‖ + 1), fun x => A.w448819.trans (forall_congr' fun i => by rw [w747348, ← not_lt]; exact not_imp_not), by
      simpa using a1.fintype_card_le_finrank, ⟨x₀, m0, ⟨w915505 m0, p1, ?_, mulVec_injective (funext fun v => ?_)⟩, E, T⟩,
    fun o => o.rec ⟨ok, le_rfl, _, (e r).trans vr⟩ fun j => ⟨w780697 _, (u1 _).ge.trans ((w097175 (a2 j).1).trans vr.le), _, (e _).trans (u1 _)⟩,
    fun j => ⟨(u1 _).le (a2 j).2.1, ?_⟩, fun κ _ Y t hY ht x hx => (w113447 x hx _ (A.w796084 hY ht)).imp fun y q =>
      ⟨q.1, ((w128473 _ _ _).ge.trans q.2).trans (le_max_left _ _)⟩, (fin _ k c (fun j => ⟨(a2 j).1, (a2 j).2.2.2.1,
        fun v u => (a2 j).2.2.2.2 v ((e _).ge u.1)⟩) 0 _ (Metric.closedBall_mem_nhds x₀ one_pos)).mono
      fun y ⟨x, u1, w780697, _, Y, u4, w801816, w287050⟩ => ⟨x, w780697, (norm_le_of_mem_closedBall u1).trans (le_max_right _ _), _, w801816,
        a3 Y ((e _).ge u4.1) ▸ w287050⟩⟩
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    exact p2
  · simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, pow_two, one_mulVec, zero_mulVec]
    exact w182631 v
  · obtain ⟨t, t0, q⟩ := (a2 j).2.2.1
    exact ((continuous_const_smul t).continuousAt.eventually (mem_interior_iff_mem_nhds.1 q)).mono fun Y a b =>
      (hs _ (a2 j).1).2.2.2 Y ((u1 _).ge b) t t0 a
end w581521.N.w931005
namespace w581521.w964983.G
open Matrix Filter Topology w581521.L NormedSpace
theorem w160348 {D : w063846} {x h : w295602 D.n ℝ} (t : w279396 D.L x h) {X : w295602 D.n ℚ} (hX : w729349 X ∈ w476996 D.L h)
    (e : ∀ u ∈ w654877 D.L h 1, ad D.L ℝ (w729349 X) *ᵥ u = u) : ∃ π : Fin 5 → w427199 D.n ℚ,
    (∀ E : Fin 5 → w427199 D.n ℝ, (∑ i, E i = 1 ∧ ∀ i, ad D.L ℝ (w729349 X) * E i = (v253188 i : ℝ) • E i) ↔ E = fun i => w343542 (π i)) ∧
    (∀ u, w729349 u ∈ w654877 D.L h 1 → π 4 *ᵥ u = u) ∧ ∑ i, π i = 1 ∧ (∀ i j, π i * π j = if i = j then π i else 0) ∧
      ∀ s : ℚ, 0 < s → D.v463352 D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) := by
  have hx := t.mem
  obtain ⟨g, g', hg, eg, w417174⟩ := t.w391106 hX e
  have w022793 := mul_eq_one_comm.1 eg
  obtain ⟨c⟩ := w240553 (hg.w715738 eg hx).2 (w319779 (h := w729349 X) (hg.w715738 eg hx) (by
    rw [w417174, hg.w178655 eg, mulVec_mulVec, mul_assoc, w022793, mul_one, ← mulVec_mulVec, t.p, mulVec_neg]))
  have hs : ∀ s ∈ c.s, ∃ i, s = v253188 i := fun s m => by
    obtain ⟨v, v0, w573381⟩ := c.w648953 s m
    have h2 := (hg.v308409 eg).w059037 (w729349 X) v
    rw [w573381, mulVec_smul, w417174, mulVec_mulVec h, w022793, one_mulVec] at h2
    exact t.v272779 (w719129.2 h2.symm) fun e => v0 (by rw [← one_mulVec v, ← eg, ← mulVec_mulVec, e, mulVec_zero])
  have hF : ∀ f, c.F f = ∑ i, f (v253188 i) • c.E (v253188 i) := fun f =>
    (c.ext f (∑ i, f (v253188 i) • fun x : ℝ => if x = v253188 i then (1 : ℝ) else 0) fun s m => by
      obtain ⟨i, rfl⟩ := hs s m
      simp [w740921.eq_iff]).trans (by simp only [map_sum, map_smul, w609625.E])
  let ι : w427199 D.n ℚ →+* w427199 D.n ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  have w942729 : ∀ (q : ℚ) M, ι (q • M) = (q : ℝ) • ι M := fun q M => Matrix.ext fun _ _ => Rat.cast_mul _ _
  have h2 : ∀ i, ∃ π, ι π = c.E (v253188 i) := fun i => by
    have := prod_mem (S := ι.range.comap c.F.toRingHom) (t := Finset.univ.erase i)
      (f := fun j => (((v253188 i - v253188 j)⁻¹ : ℚ) : ℝ) • (id - (v253188 j : ℝ) • 1)) fun j _ =>
        ⟨(v253188 i - v253188 j)⁻¹ • (ad D.L ℚ X - v253188 j • 1), by
          show _ = c.F _
          rw [w942729, map_sub, w942729, map_one, map_smul, map_sub, map_smul, map_one, c.id, w691207]
          rfl⟩
    refine this.imp fun π e => e.trans (c.ext _ _ fun s m => ?_)
    obtain ⟨k, rfl⟩ := hs s m
    rw [Finset.prod_apply]
    by_cases e : k = i
    · rw [e, if_pos rfl]
      refine Finset.prod_eq_one fun j m => ?_
      have : (v253188 i : ℝ) - v253188 j ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne (w740921.ne (Finset.ne_of_mem_erase m).symm))
      simp [this]
    · rw [if_neg (Rat.cast_injective.ne (w740921.ne e))]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, Finset.mem_univ k⟩) (by simp)
  choose π hπ using h2
  refine ⟨π, fun E => ⟨fun ⟨a, b⟩ => funext fun i => mulVec_injective (funext fun v => ?_), ?_⟩, fun u ha => ?_, inj ?_,
    fun i j => inj ?_, fun s s0 => ?_⟩
  · have k : ∀ j, ad D.L ℝ (w729349 X) *ᵥ E j *ᵥ v = (v253188 j : ℝ) • E j *ᵥ v := fun j => by rw [mulVec_mulVec, b, smul_mulVec]
    have := congrArg (c.E (v253188 i) *ᵥ · *ᵥ v) a
    simp only [sum_mulVec, mulVec_sum, one_mulVec] at this
    rw [show w343542 (π i) = _ from hπ i, ← this, Finset.sum_eq_single i (fun j _ n =>
      c.w122294 (k j) (Rat.cast_injective.ne (w740921.ne n))) (by simp), c.w859079 (k i)]
  · rintro rfl
    refine ⟨?_, fun i => mulVec_injective (funext fun v => ?_)⟩
    · rw [← map_one c.F, hF]
      exact Finset.sum_congr rfl fun i _ => (hπ i).trans (one_smul _ _).symm
    · beta_reduce
      rw [← mulVec_mulVec, smul_mulVec, show w343542 (π i) = _ from hπ i, c.w335017]
  · have := c.w859079 (a := v253188 4) ((e _ ha).trans (by rw [show v253188 4 = 1 by norm_num [v253188], Rat.cast_one, one_smul]))
    rw [← hπ, show ι (π 4) *ᵥ _ = _ from w506176 _ _] at this
    exact funext fun i => Rat.cast_injective (congrFun this i)
  · rw [map_sum, map_one, ← map_one c.F, hF]
    simp [hπ]
  · rw [map_mul, apply_ite ι, map_zero, hπ, hπ, w609625.E, w609625.E, ← map_mul, ← map_zero c.F, ← apply_ite c.F]
    refine c.ext _ _ fun s m => ?_
    obtain ⟨k, rfl⟩ := hs s m
    by_cases e : i = j
    · simp [e]
    · simpa [e, w740921.eq_iff] using fun (a : k = j) (b : k = i) => e (b.symm.trans a)
  have h3 := w445618 D ((-2 * Real.log s) • w729349 X)
  rw [w758509, show (-2 * Real.log s) • ad D.L ℝ (w729349 X) = c.F ((-2 * Real.log s) • id) by rw [map_smul, c.id], c.exp,
    show c.F _ = ι (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a) by
      rw [hF, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [w942729, hπ, Rat.cast_zpow, ← Real.exp_log (zpow_pos (Rat.cast_pos.2 s0) _), Real.log_zpow]
      refine congrArg (Real.exp · • _) ?_
      simp only [v253188, Pi.smul_apply, id, smul_eq_mul]
      push_cast
      ring] at h3
  generalize ∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a = α at h3
  refine ⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun e => h3.1.1.ne_zero ?_))).trans (Fintype.card_fin _),
    rfl, fun z => inj ?_, h3.2⟩
  · rw [← RingHom.map_det, e, map_zero]
  · have := h3.1.2 (w729349 z)
    rw [show ι α *ᵥ _ = _ from w506176 _ _, w691207, w691207] at this
    rw [map_mul, map_mul]
    exact this

end w581521.w964983.G
