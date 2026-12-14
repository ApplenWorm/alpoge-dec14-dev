import P.M30787
import P.M28101
import P.M08780
import P.M04286

set_option autoImplicit false
noncomputable section
namespace w581521.w704916.P
open Matrix Finset Complex Filter Topology w581521.L
open w240050 (w151962)
open w933418 (v083616)
open w397618 (w340002 w534253 w057085)
open v783488.w851393 (w959996)
variable {D : w063846} {K : w151962 D} {μ : w018474 K} {n N : ℕ} {c : v405338 μ n} {y : w295602 D.n ℝ} {ι κ κ' : Type}
local notation "w243174" => algebraMap ℂ (w018474.M μ)

variable (μ y) in
def w445168 (S : Matrix ι κ μ.M) (S' : Matrix ι κ ℂ) : Prop := ∀ i j, w820043 μ y (S i j) (S' i j)
section
variable (hy : y ∈ D.X)
include hy
theorem w445168.mul [Fintype κ] {S : Matrix ι κ μ.M} {S'} {T : Matrix κ κ' μ.M} {T'} (h : w445168 μ y S S') (h' : w445168 μ y T T') :
    w445168 μ y (S * T) (S' * T') := fun i j => w820043.v078602 hy (fun k => (h i k).mul hy (h' k j)) univ
theorem w445168.const (S : Matrix ι κ ℂ) : w445168 μ y (S.map w243174) S := fun i j => w820043.const hy (S i j)
theorem w820043.v580090 [Fintype κ] {u v : κ → μ.M} {u' v'} (h : ∀ i, w820043 μ y (u i) (u' i)) (h' : ∀ i, w820043 μ y (v i) (v' i)) :
    w820043 μ y (u ⬝ᵥ v) (u' ⬝ᵥ v') := w820043.v078602 hy (fun k => (h k).mul hy (h' k)) univ
theorem w820043.int (z : ℤ) : w820043 μ y z z := (congrArg (w820043 μ y · _) (map_intCast w243174 z)).mp (w820043.const hy _)
theorem w445168.det {S : w427199 N μ.M} {S'} (h : w445168 μ y S S') : w820043 μ y S.det S'.det := by
  rw [det_apply', det_apply']
  exact w820043.v078602 hy (fun σ => (w820043.int hy _).mul hy (w820043.v227210 hy (fun i => h _ _) univ)) univ
theorem w445168.v654344 {s : Fin N → w427199 N μ.M} {s'} (h : ∀ i, w445168 μ y (s i) (s' i)) {u u'} (h' : ∀ i, w820043 μ y (u i) (u' i)) :
    w445168 μ y (v654344 s u) (v654344 s' u') := fun i j => by
  rw [w704916.v654344, w704916.v654344, Matrix.sum_apply, Matrix.sum_apply]
  exact w820043.v078602 hy (fun k => (h' k).mul hy (h k i j)) univ
theorem w445168.v122109 : w445168 μ y (1 : w427199 N μ.M) 1 := (congrArg (w445168 μ y · 1) (Matrix.map_one _ (map_zero w243174) (map_one w243174))).mp (.const hy 1)
theorem w445168.v308409 {S : w427199 N μ.M} {S'} (h : w445168 μ y S S') (d : S'.det ≠ 0) : IsUnit S.det ∧ w445168 μ y S⁻¹ S'⁻¹ := by
  have e := h.det hy
  have u : IsUnit S.det := Ne.isUnit fun z => d (e.2.symm.trans (z ▸ (w820043.v665726 hy).2))
  have m := inv_mem' (μ.O y).toSubring (mul_nonsing_inv S u) (fun i j => (h i j).1)
    (((μ.hom y hy).2.2.2 _ e.1).1 (e.2.trans_ne d))
  have := h.mul hy (T' := S⁻¹.map (μ.val y)) fun i j => ⟨m i j, rfl⟩
  rw [mul_nonsing_inv S u] at this
  rw [inv_eq_right_inv (Matrix.ext fun i j => (this i j).2.symm.trans (w445168.v122109 hy i j).2)]
  exact ⟨u, fun i j => ⟨m i j, rfl⟩⟩
theorem w644857 {a a' : μ.M} (h : ∀ᶠ x in 𝓝[D.X] y, ∃ z, w820043 μ x a z ∧ w820043 μ x a' z) : a = a' := by
  have e : ∀ᶠ x in 𝓝[D.X] y, w820043 μ x (a + -a') 0 := (h.and self_mem_nhdsWithin).mono fun x ⟨⟨z, p, q⟩, m⟩ =>
    add_neg_cancel z ▸ p.add m (q.v480196 m)
  exact add_neg_eq_zero.1 (((μ.hom y hy).2.2.2 _ (e.self_of_nhdsWithin hy).1).2.2.2.2.1 (e.mono fun x p => p.2))
theorem w926634 [Finite ι] {a : ι → μ.M} (h : ∀ i, a i ∈ μ.O y) : ∀ᶠ x in 𝓝[D.X] y, ∀ i, a i ∈ μ.O x :=
  eventually_all.2 fun i => ((μ.hom y hy).2.2.2 _ (h i)).2.2.1
theorem e721402 : ∃ S : w427199 D.n μ.M, ∀ x ∈ D.X, w445168 μ x S (w964983.P.E D x) := by
  refine ⟨1 + ad D.L μ.M (K.B.map w243174 *ᵥ μ.v) + w243174 2⁻¹ • (ad D.L μ.M (K.B.map w243174 *ᵥ μ.v) * ad D.L μ.M (K.B.map w243174 *ᵥ μ.v)),
    fun x m i j => ?_⟩
  have Z : w445168 μ x (ad D.L μ.M (K.B.map w243174 *ᵥ μ.v)) (ad D.L ℂ (K.B *ᵥ K.cd x)) :=
    w445168.v654344 m (fun k i j => w820043.int m _) fun k => w820043.v580090 m (w445168.const m K.B k) (μ.hom x m).2.1
  rw [w964983.P.E, ← (K.bij.2 x m).2.2, w063846.e2, sq]
  exact ((w445168.v122109 m i j).add m (Z i j)).add m ((w820043.const m _).mul m (Z.mul m Z i j))
end
theorem w455979 [Fintype ι] (a : ι → μ.M) : ∃ y ∈ D.X, ∀ i, a i ∈ μ.O y := by
  choose b w747348 w583709 w462446 using fun i => (μ.hom _ w964983.P.w350410).2.2.1 (a i)
  obtain ⟨x, p, m, q, r⟩ := ((not_eventually.1 (mt ((μ.hom _ w964983.P.w350410).2.2.2 _ (prod_mem fun i (_ : i ∈ univ) => w747348 i)).2.2.2.2.1
    (prod_ne_zero_iff.2 fun i _ => w583709 i))).and_eventually (.and self_mem_nhdsWithin
      ((w926634 w964983.P.w350410 w747348).and (w926634 w964983.P.w350410 w462446)))).exists
  refine ⟨x, m, fun i => inv_mul_cancel_left₀ (w583709 i) (a i) ▸ mul_mem (((μ.hom x m).2.2.2 _ (q i)).1 fun z => p ?_) (r i)⟩
  exact (w820043.v227210 m (fun i => ⟨q i, rfl⟩) univ).2.trans (prod_eq_zero (mem_univ i) z)
theorem w847823 {a a' : μ.M} (h : ∀ y ∈ D.X, a ∈ μ.O y → w820043 μ y a' (μ.val y a)) : a = a' :=
  let ⟨y, m, p⟩ := w455979 fun _ : Unit => a
  w644857 m (((w926634 m p).and self_mem_nhdsWithin).mono fun x q => ⟨_, ⟨q.1 (), rfl⟩, h x q.2 (q.1 ())⟩)
theorem w032700 {α : w427199 D.n ℚ} {π π' : μ.M ≃ₐ[ℂ] μ.M} (p : μ.w209100 α π) (p' : μ.w209100 α π') (a : μ.M) : π a = π' a :=
  w847823 fun y m o => have o' := ((p' a).2 y m).1.2 (((p a).2 y m).1.1 o)
    ⟨o', (((p' a).2 y m).2 o').trans (((p a).2 y m).2 o).symm⟩
theorem w435883 {α : w427199 D.n ℚ} {π : μ.M ≃ₐ[ℂ] μ.M} (u : IsUnit (v083616 α).det) (p : μ.w209100 α π) (h : ∀ b, π (c.t b) = c.t b)
    (w : List (Fin n)) (b : Fin n) : (π ∘ c.row w b) ᵥ* (v083616 α).map w243174 = c.row w b := by
  have e : (pull c u p).δ = c.δ := funext fun j => Derivation.ext fun a => by
    rw [w303268 c]
    simp [fun i => (congrArg ((pull c u p).δ j) (h i)).symm.trans ((pull c u p).dt j i)]
  rw [← w831363 c u p]
  exact funext fun k => by rw [v405338.row, e]; exact congrArg (fun z => w.foldr _ (μ.ξ _ z)) (h b)
theorem w474364 {A : Type} [CommRing A] {P : w544874 A N n} {φ : A →+* μ.M} {𝓔} (h : Real c P φ 𝓔) (w : List (Fin n)) (b : Fin n) :
    (φ ∘ P.w324956 w b) ᵥ* 𝓔 = c.row w b := by
  induction w with
  | nil => exact (h.co b).2.2.1
  | cons i w ih =>
    refine Eq.trans ?_ ((w705048 ((c.δ i).restrictScalars ℤ) _ 𝓔).symm.trans (congrArg (c.δ i ∘ ·) ih))
    rw [show 𝓔.map ((c.δ i).restrictScalars ℤ) = _ from (h.co i).2.2.2, ← vecMul_vecMul, ← add_vecMul]
    exact congrArg (· ᵥ* 𝓔) (funext fun k => (map_add φ _ _).trans (congrArg₂ _ ((h.co i).2.1 _) (φ.map_vecMul _ _ k)))
theorem v453422 {F : Type} [Field F] {m : ℕ} {E : Matrix (Fin N) (Fin m) F} (h : E.rank = N) : ∃ X : Matrix (Fin m) (Fin N) F, E * X = 1 := by
  obtain ⟨g, e⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun F).symm))
  exact ⟨LinearMap.toMatrix' g, ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e x⟩
theorem w962307 {F : Type} [Field F] {m : ℕ} {E : Matrix (Fin N) (Fin m) F} {X : Matrix (Fin m) (Fin N) F} (h : E * X = 1) : E.rank = N :=
  le_antisymm (rank_le_height E) ((show N = (E * X).rank by rw [h, rank_one, Fintype.card_fin]).trans_le (rank_mul_le_left _ _))

theorem w167635 (w109143 : w581521.N.w781405) (w636601 : w078078) (r : c.w799124 y) {z : w295602 D.n ℂ} (h0 : ∀ b, (μ.val y ∘ c.row [] b) ⬝ᵥ z = 0)
    (h1 : ∀ i b, (μ.val y ∘ c.row [i] b) ⬝ᵥ z = if i = b then -1 else 0) : ∃ p, D.w046811 y *ᵥ p = I • p ∧ ad D.L ℂ (-p) ^ 3 = 0 ∧
      w581521.N.v298013 D (D.e2 (-p)) ∧ D.e2 (-p) *ᵥ (-I • v337716 y) = -I • v337716 y + p ∧ w176945 D (z - (-I • v337716 y + p)) := by
  obtain ⟨k, v⟩ := (w636601 D K μ n c).2 y r
  have e := v783488.w851393.w366738 (w959996 r.1) (z - -I • v337716 y)
  have w253539 : D.w046811 y *ᵥ v337716 y = 0 := funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (w605519 (v337716 y) (v337716 y)) k)
  have q := (k (z - -I • v337716 y)).2.1.1 fun w b l => match w, l with
    | [], _ => by
      rw [dotProduct_sub, h0, dotProduct_smul, (k _).1.2 (by simp [v783488.w851393.w243478, w253539]) [] b le_rfl, smul_zero, sub_zero]
    | [i], _ => by rw [dotProduct_sub, h1, dotProduct_smul, v]; split_ifs <;> simp
  generalize D.v132842 y *ᵥ (z - -I • v337716 y) = p at e q
  have e' : D.w046811 y *ᵥ -p = I • -p := by rw [mulVec_neg, e, smul_neg]
  have w915672 : ad D.L ℂ (-p) ^ 3 = 0 := ext_iff_mulVec.2 fun x => by
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact v783488.w851393.w850106 (E := (D.w046811 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (v783488.w851393.w778835 (w959996 r.1)) (v783488.w851393.shift e') x
  have a : ad D.L ℂ (-p) *ᵥ (-I • v337716 y) = p := by
    rw [mulVec_smul, w605519, show ad D.L ℂ (v337716 y) *ᵥ -p = _ from e', neg_smul_neg, smul_smul, I_mul_I, neg_smul_neg, one_smul]
  refine ⟨p, e, w915672, (w109143 D).1 _ w915672, ?_, by rwa [← sub_sub]⟩
  rw [w063846.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, a, w846479, neg_mulVec,
    show ad D.L ℂ p *ᵥ p = 0 from funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (w605519 p p) k), neg_zero, smul_zero,
    add_zero]

variable {T : w534253} {o : w057085 T D} {m : T.w558391} {ψ : T.F →+* μ.M} (w265582 : w758121 μ o m ψ) {x : T.X}
theorem w644635 : Function.Injective T.ι := IsFractionRing.injective _ _
theorem w584038 (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
theorem w185959 (c : w340002) : T.v593690 0 (algebraMap w340002 T.R c) := fun s x => by simp
theorem w053239 (i : m.κ) : m.z i ∈ T.v062926 m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem w653165 (g : T.G) : IsUnit (v083616 (o.mat g)).det := isUnit_det_of_right_inverse (B := v083616 (o.mat g⁻¹))
  ((Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans (by rw [← map_mul, mul_inv_cancel, map_one]; simp))
theorem w995280 {g : T.G} {π} (p : w497977 g π) (h : g ∈ m.Γ) {a z} (v : Val m.Γ x a z) : π a = a := by
  obtain ⟨j, f, f1, f', f2, -, -, z0, e, -⟩ := v
  have := congrArg (T.ext (T.ρ g⁻¹).toRingEquiv) e
  rw [map_mul, w584038, w584038, ← p] at this
  exact T.φ.injective (mul_right_cancel₀ ((map_ne_zero_iff _ w644635).2 fun z => z0 (by rw [z, map_zero]))
    (((congrArg (fun s => _ * T.ι s) (f2 _ (inv_mem h)).symm).trans this).trans ((congrArg _ (f1 _ (inv_mem h))).trans e.symm)))
theorem w127661 (a : w688233 m n) (h : a.w231743 x) (b : Fin n) : ∃ z, Val m.Γ x (a.t b) z :=
  have z0 := left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne h)
  ⟨_, 1, _, w053239 _, _, w053239 _, m.w617143 _, m.w617143 _, z0, by
    rw [(a.ht b).1, div_mul_cancel₀ _ ((map_ne_zero_iff _ w644635).2 fun z => z0 (by rw [z, map_zero]))], div_mul_cancel₀ _ z0⟩
include w265582
theorem w186416 (va : w026662) {g : T.G} (h : g ∈ m.Γ) {π} (p : μ.w209100 (o.mat g) π) {a z} (v : Val m.Γ x a z) : π (ψ a) = ψ a := by
  obtain ⟨π₀, q, -⟩ := (va T).2.1 g
  obtain ⟨π', p1, p2⟩ := w265582.pull g π₀ q
  rw [w032700 p p1, ← p2, w995280 q h v]
variable {L : Subring T.F} (hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z)
include hL
theorem w839043 (f : L) : ψ f ∈ μ.O (o.pr x) := let ⟨_, h⟩ := (hL _).1 f.2; ((w265582.val _ _ _).1 (v584202 h)).1
theorem w996258 (va : w026662) (f : L) (h : μ.val (o.pr x) (ψ f) ≠ 0) : f.1⁻¹ ∈ L := by
  obtain ⟨L', ε, a, b⟩ := (va T).1 m.Γ x
  obtain ⟨z, v⟩ := (hL _).1 f.2
  obtain ⟨p, e⟩ := (a _ _).1 v
  exact (hL _).2 ⟨_, (a _ _).2 ⟨b ⟨_, p⟩ (e.trans_ne (((w265582.val _ _ _).1 (v584202 v)).2 ▸ h)), rfl⟩⟩
theorem v891008 [Fintype κ] (a : κ → μ.M) (h : ∀ j, a j ∈ μ.O (o.pr x) ∧ ∀ γ ∈ m.Γ, ∀ π, μ.w209100 (o.mat γ) π → π (a j) = a j) :
    ∃ (k : ℕ) (z : Fin k → ℂ) (g : Fin k → L) (f : Fin k → κ → L), LinearIndependent w340002 z ∧
      (∃ i, μ.val (o.pr x) (ψ (g i)) ≠ 0) ∧ ∀ j, a j * ∑ i, z i • ψ (g i) = ∑ i, z i • ψ (f i j) := by
  classical
  have hy : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
  have w459056 : Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}) = (Algebra.adjoin ℂ (L.map ψ : Set μ.M)).toSubmodule := by
    rw [Algebra.adjoin_eq_span, ← Set.ext hL]
    exact congrArg (fun s : Submonoid μ.M => Submodule.span ℂ (s : Set μ.M)) (Submonoid.closure_eq (L.map ψ).toSubmonoid).symm
  choose g g1 g2 w731638 using fun j => w265582.inv x (a j) (h j).1 (h j).2
  have go : ∀ j, g j ∈ μ.O (o.pr x) := fun j => (Submodule.span_le (p := (μ.O _).toSubmodule)).2
    (by rintro _ ⟨f, p, rfl⟩; exact w839043 w265582 hL ⟨f, (hL f).2 p⟩) (g1 j)
  have s : ∀ j : Option κ, j.elim 1 a * ∏ i, g i ∈ Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}) := fun j => by
    rw [w459056] at g1 w731638 ⊢
    cases j with
    | none => exact Subalgebra.mul_mem _ (one_mem _) (Subalgebra.prod_mem _ fun i _ => g1 i)
    | some j =>
      rw [← mul_prod_erase _ _ (mem_univ j), ← mul_assoc]
      exact Subalgebra.mul_mem _ (w731638 j) (Subalgebra.prod_mem _ fun i _ => g1 i)
  choose r cf v e using fun j => Submodule.mem_span_set'.1 (s j)
  choose f f1 f2 using fun j l => (v j l).2
  have w220534 : ∀ q : w340002, ∃ f : L, ψ f = w243174 q := fun q => by
    obtain ⟨f, p⟩ := (T.w101846 _).2 ⟨0, algebraMap w340002 _ q, algebraMap w340002 _ 1, w185959 _, w185959 _, rfl⟩
    have : ∀ x, Val m.Γ x f q := fun x => ⟨0, _, fun g _ => (T.ρ g).commutes q, _, fun g _ => (T.ρ g).commutes 1, w185959 _,
      w185959 _, by simp, by simp [p], by simp⟩
    refine ⟨⟨f, (hL f).2 ⟨_, this x⟩⟩, (w847823 fun y p _ => ?_).symm⟩
    obtain ⟨x, rfl⟩ := o.im.1.ge p
    exact (w820043.const (μ := μ) p _).2.symm ▸ (w265582.val _ _ _).1 (v584202 (this x))
  choose u hu using w220534
  let W := Submodule.span w340002 (Set.range fun p : Σ j, Fin (r j) => cf p.1 p.2)
  have : Module.Finite w340002 W := .span_of_finite _ (Set.finite_range _)
  let β := Module.finBasis w340002 W
  have q : ∀ j, j.elim 1 a * ∏ i, g i = ∑ i, (β i).1 • ψ (∑ l, u (β.repr ⟨cf j l, Submodule.subset_span ⟨⟨j, l⟩, rfl⟩⟩ i) *
      ⟨f j l, (hL _).2 (f1 j l)⟩ : L) := fun j => by
    simp only [← e, AddSubmonoidClass.coe_finset_sum, Subring.coe_mul, map_sum, map_mul, hu, f2, smul_sum, ← Algebra.smul_def,
      smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_smul]
    refine congrArg (· • _) ((congrArg Subtype.val (β.sum_repr ⟨cf j l, Submodule.subset_span ⟨⟨j, l⟩, rfl⟩⟩)).symm.trans ?_)
    rw [AddSubmonoidClass.coe_finset_sum]
    exact sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨_, _, _, fun i j => _, β.linearIndependent.map' W.subtype W.ker_subtype, not_forall.1 fun z => ?_,
    fun j => (congrArg _ ((q none).symm.trans (one_mul _))).trans (q (some j))⟩
  refine prod_ne_zero_iff.2 (fun i _ => g2 i) ((w820043.v227210 hy (fun i => ⟨go i, rfl⟩) univ).2.symm.trans ?_)
  rw [← one_mul (∏ i, g i), show 1 * ∏ i, g i = _ from q none]
  simpa using (w820043.v078602 hy (fun i => w820043.smul hy (β i).1 ⟨w839043 w265582 hL _, z i⟩) univ).2

end w581521.w704916.P
