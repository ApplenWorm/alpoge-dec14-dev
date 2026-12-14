import P.M35776

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.R
open Matrix Complex Module w581521.L w581521.w234091 w581521.E w581521.LT w581521.E.w344946
open LieAlgebra (IsSimple)
open w926680 (w871141)
open Submodule (map comap)

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsSimple ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤}
theorem w784352 (_ : H.IsCartanSubalgebra) : ∃ r, Nonempty (LieAlgebra.Basis (Fin r) H) := by
  classical
  have : IsAddTorsionFree 𝔤 := .of_isTorsionFree ℂ 𝔤
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (LieAlgebra.Basis ι H) := ⟨_, inferInstance,
    (LieAlgebra.exists_basis_of_base (LieAlgebra.IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  have g := (Fintype.equivFin ι).symm
  exact ⟨_, ⟨⟨b.A.submatrix g g, b.h ∘ g, b.e ∘ g, b.f ∘ g, by rw [g.surjective.range_comp]; exact b.5, by
    rw [g.surjective.range_comp, g.surjective.range_comp]; exact b.6, b.7.comp g g.injective, nondegenerate_of_det_ne_zero (by
      rw [det_submatrix_equiv_self]; exact b.8.det_ne_zero), fun _ => b.9 _, fun _ _ => b.10 _ _, fun _ _ => b.11 _ _,
    fun _ _ => b.12 _ _, fun _ _ d => b.13 _ _ (g.injective.ne d)⟩⟩⟩
theorem v072991 (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅x, ⁅x, y⁆⁆ = 0) → y ∈ H) :
    ∃ r, Nonempty (LieAlgebra.Basis (Fin r) H) :=
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  w784352 ⟨inferInstance, le_antisymm (fun y m => a' y fun x k =>
    a x k _ ((LieSubalgebra.mem_normalizer_iff' H y).1 m x k)) H.le_normalizer⟩
theorem v576431 {r : ℕ} (b : LieAlgebra.Basis (Fin r) H) (s : b.A.IsSymm) {x y : 𝔤} (h : ∀ t : H, (∃ z : ℂ, ⁅t.1, x⁆ = z • x) ∧
    ∃ z : ℂ, ⁅t.1, y⁆ = z • y) (u : x ∉ H) (v : ⁅x, y⁆ ∉ H) : ⁅x, ⁅x, y⁆⁆ = 0 := by_contra fun d => by
  obtain ⟨J, _, B, w, W⟩ := w117333 b
  obtain ⟨N, w530770⟩ := w399549 (w322225 b) s
  let P := fun (y : 𝔤) (v : Fin r → ℤ) => ∀ t : H, ⁅t.1, y⁆ = (∑ k, v k * b.baseSupp k t) • y
  have ex : ∀ y ≠ 0, ∃ j, B.repr y j ≠ 0 := fun y n => Finsupp.ne_iff.1 ((map_ne_zero_iff _ B.repr.injective).2 n)
  have p0 : ∀ y ≠ 0, (∀ t : H, ∃ z : ℂ, ⁅t.1, y⁆ = z • y) → ∃ v, P y v := fun y n k => (ex y n).elim fun j m =>
    ⟨w j, fun t => (k t).elim fun z e => W.v479243 e m ▸ e⟩
  have p1 : ∀ {y y' v v'}, P y v → P y' v' → P ⁅y, y'⁆ (v + v') := fun a a' t => by
    simp only [leibniz_lie t.1, a t, a' t, smul_lie, lie_smul, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, add_smul]
  have p2 : ∀ {y v}, P y v → y ≠ 0 → v ⬝ᵥ b.A *ᵥ v ≤ 2 ∧ (y ∉ H → v ⬝ᵥ b.A *ᵥ v = 2) := fun {y v} a n => by
    obtain ⟨j, m⟩ := ex y n
    by_cases z : v = 0
    · exact ⟨by simp [z], fun k => absurd (v049065 (W := H.toSubmodule) B fun j m => W.tor j ((W.wt a m).trans z)) k⟩
    · exact have := w530770.w607493 (W.wt a m ▸ W.w022064 j (W.wt a m ▸ z) :); ⟨this.le, fun _ => this⟩
  have n1 : x ≠ 0 := fun e => u (e ▸ zero_mem H)
  have w570428 : y ≠ 0 := fun e => d (by simp [e])
  obtain ⟨p, a⟩ := p0 x n1 fun t => (h t).1
  obtain ⟨q, a'⟩ := p0 y w570428 fun t => (h t).2
  have w087246 := (p2 a n1).2 u
  have w105579 := (p2 a' w570428).1
  have w358612 := (p2 (p1 a a') fun e => v (e ▸ zero_mem H)).2 v
  have w862949 := (p2 (p1 a (p1 a a')) d).1
  simp only [mulVec_add, add_dotProduct, dotProduct_add] at w358612 w862949
  omega
end

variable {n : ℕ} {L : w148367 n} {S T T₀ : Submodule ℂ (w295602 n ℂ)} {e ε : w427199 n ℂ}
theorem w496833.top (s : w496833 L S) : w496833 L ⊤ := ⟨fun _ _ _ _ => trivial, fun x k a _ => by
  rw [v027078, w891079, show ad L ℂ x = 0 from ext_iff_mulVec.2 fun b => by
    rw [w605519, show _ *ᵥ x = 0 from k b trivial, neg_zero, zero_mulVec], zero_mul, trace_zero],
  s.inv.imp fun _ h => ⟨h.1, fun _ _ => trivial, h.2.2⟩⟩
theorem w609625.v056009 (h : w609625 L S e) (s : w496833 L S) : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤) (_ : FiniteDimensional ℂ 𝔤)
    (_ : IsSimple ℂ 𝔤) (j : 𝔤 →ₗ[ℂ] w295602 n ℂ) (p : w295602 n ℂ →ₗ[ℂ] 𝔤), (∀ x, p (j x) = x) ∧ (∀ a, j (p a) = e *ᵥ a) ∧
      ∀ x y, j ⁅x, y⁆ = w059037 L (j x) (j y) := by
  letI := w797567 L ℂ
  letI := la L ℂ
  let K : LieSubalgebra ℂ (w295602 n ℂ) := { LinearMap.eqLocus e.mulVecLin LinearMap.id with
    lie_mem' := fun {a b} (u : e *ᵥ a = a) v => h.w001567 a (u ▸ h.le a) b v }
  obtain ⟨x, x1, w838305⟩ := h.ex
  refine ⟨K, _, _, inferInstance, ⟨fun I => or_iff_not_imp_left.2 fun d => eq_top_iff.2 fun b _ => ?_, fun a => w838305 (h.w382957 s x1
    fun b u => congrArg Subtype.val (a.trivial ⟨b, u⟩ ⟨x, x1⟩))⟩, K.incl.toLinearMap, e.mulVecLin.codRestrict K.toSubmodule h.w221971,
    fun x => Subtype.ext x.2, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨z, w617143, w020316⟩ := (Submodule.ne_bot_iff I.toSubmodule).1 (mt (LieSubmodule.toSubmodule_eq_bot I).1 d)
  obtain ⟨c, c1, c2⟩ := h.min (I.toSubmodule.map K.incl.toLinearMap) (fun a u _ ⟨c, v, w⟩ t => ⟨⁅(⟨_, h.w221971 a⟩ : K), c⁆,
    I.lie_mem v, (congrArg (w059037 L _) w).trans (h.v089970 s (s.sub a u) t).symm⟩) z ⟨z, w617143, rfl⟩ z.2 (fun d => w020316 (Subtype.ext d)) b
  exact (Subtype.ext (c2.trans b.2) : c = b) ▸ c1
variable (L S T) in
def w873598 : Prop := (∀ t ∈ T, (∀ b ∈ S, w059037 L t b ∈ S) ∧ ∀ t' ∈ T, w059037 L t t' = 0) ∧ ∀ z ∈ S, (∀ t ∈ T, w059037 L t (w059037 L t z) = 0) → z ∈ T
theorem w609625.tor (h : w609625 L S e) (s : w496833 L S) (c : w873598 L S T) : ∀ t ∈ T, e *ᵥ t ∈ T := fun t u => c.2 _ (h.le t) fun a v => by
  rw [← h.v473848 s (c.1 a v).1, (c.1 a v).2 t u, mulVec_zero, w059037, mulVec_zero]
theorem w609625.v072991 (h : w609625 L S e) (s : w496833 L S) (c : w873598 L S T) : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤)
    (_ : FiniteDimensional ℂ 𝔤) (_ : IsSimple ℂ 𝔤) (j : 𝔤 →ₗ[ℂ] w295602 n ℂ) (p : w295602 n ℂ →ₗ[ℂ] 𝔤) (H : LieSubalgebra ℂ 𝔤) (r : ℕ)
    (_ : LieAlgebra.Basis (Fin r) H), (∀ x, p (j x) = x) ∧ (∀ a, j (p a) = e *ᵥ a) ∧ (∀ x, e *ᵥ j x = j x) ∧
      (∀ x, x ∈ H ↔ j x ∈ T) ∧ ∀ a, (∀ b ∈ S, w059037 L a b ∈ S) → ∀ y, j ⁅p a, y⁆ = w059037 L a (j y) := by
  obtain ⟨𝔤, _, _, _, _, j, p, w630743, w367541, w030712⟩ := h.v056009 s
  have w437510 : ∀ x, e *ᵥ j x = j x := fun x => by rw [← w367541, w630743]
  have w908106 : ∀ a, (∀ b ∈ S, w059037 L a b ∈ S) → ∀ y, j ⁅p a, y⁆ = w059037 L a (j y) := fun a u y => by rw [w030712, w367541, ← h.v089970 s u (w437510 y)]
  have w851291 : ∀ x y, j x ∈ T → j y ∈ T → ⁅x, y⁆ = 0 := fun x y u v => by rw [← w630743 ⁅x, y⁆, w030712, (c.1 _ u).2 _ v, map_zero]
  obtain ⟨r, ⟨b⟩⟩ := R.v072991 (H := ⟨T.comap j, fun u v => Set.mem_of_eq_of_mem (w851291 _ _ u v) (zero_mem (T.comap j))⟩)
    (fun x u y v => w851291 x y u v) fun y k => c.2 _ (w437510 y ▸ h.le _) fun t u => by
      rw [← w908106 t (c.1 t u).1, ← w908106 t (c.1 t u).1, k _ (show j (p t) ∈ T from w367541 t ▸ h.tor s c t u), map_zero]
  exact ⟨𝔤, _, _, ‹_›, ‹_›, j, p, _, r, b, w630743, w367541, w437510, fun _ => Iff.rfl, w908106⟩
variable (L) in
abbrev w784294 (a : w295602 n ℂ) (z : ℂ) := Module.End.eigenspace (ad L ℂ a).mulVecLin z
variable (L e) in
abbrev v990159 := ⨅ a ∈ LinearMap.range e.mulVecLin, LinearMap.ker (ad L ℂ a).mulVecLin
theorem w421706 {a y : w295602 n ℂ} {z : ℂ} : y ∈ w784294 L a z ↔ w059037 L a y = z • y := Module.End.mem_eigenspace_iff

theorem w999186 (ty : w512857) (w457948 : Lie.v824674) (s : w496833 L S) (h : w609625 L S e) (h₀ : w609625 L ⊤ ε) (w221971 : ε * e = e) (c : w873598 L ⊤ T) (c₀ : w873598 L S T₀)
    (l : T₀ ≤ T) {m : (ℂ ≃+* ℂ) → w295602 n ℂ} (m1 : ∀ σ, m σ ∈ T₀ ∧ ∀ y, w059037 L (m σ) (w059037 L (m σ) (w059037 L (m σ) y)) = w059037 L (m σ) y)
    (w173738 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : w295602 n ℂ →ₗ[ℂ] Matrix ι ι ℂ), (∀ a, R (e *ᵥ a) = R a) →
      (∀ a, (∀ b ∈ S, w059037 L a b ∈ S) → ∀ b, R (w059037 L a b) = R a * R b - R b * R a) →
      (∀ σ, ∃ X, X * X = -1 ∧ ∀ b, X * R b - R b * X = (2 * I) • R (w059037 L (m σ) b)) → R = 0) :
    (∀ y, (∀ t ∈ T₀, e *ᵥ t = t → w059037 L t y = 0) → y ∈ LinearMap.range e.mulVecLin ⊔ v990159 L e) ∧
    4 ≤ finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ T₀) ∧ ∃ σ ν, (∀ a b c, ε *ᵥ a = a → (∀ s ∈ T, (∃ z, a ∈ w784294 L s z) ∧
      ∃ z, b ∈ w784294 L s z) → a ∉ T → c = w059037 L a b → c ∉ T → w059037 L a c = 0) ∧ ν ∈ T ∧ ε *ᵥ ν = ν ∧ ⨆ i : ℤ, w784294 L ν i = ⊤ ∧
      finrank ℂ ↥(v990159 L e ⊓ w784294 L (ε *ᵥ m σ) 1) < finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ w784294 L (ε *ᵥ m σ) 1) ∧
      ((ε *ᵥ m σ ∈ LinearMap.range e.mulVecLin ∧ ⨆ i : ℤ, w784294 L ν (2 * i) = LinearMap.range e.mulVecLin ⊔ v990159 L e) ∨
        ((w784294 L ν 0).map ε.mulVecLin = LinearMap.range e.mulVecLin ⊔ T.map ε.mulVecLin ∧ finrank ℂ (T.map ε.mulVecLin) ≤ 7)) := by
  obtain ⟨𝔤, _, _, _, _, j, p, H, r, b, w630743, w367541, w030712, w437510, w908106⟩ := h₀.v072991 s.top c
  obtain ⟨𝔰, _, _, _, _, i, q, H', r', b', w674330, w399631, w514551, w532452, w760360⟩ := h.v072991 s c₀
  replace w908106 := fun a => w908106 a fun _ _ => trivial
  have w828903 : Function.Injective j := Function.LeftInverse.injective w630743
  have ii : Function.Injective i := Function.LeftInverse.injective w674330
  have w851291 : ∀ x y, w059037 L (j x) y = j ⁅x, p y⁆ := fun x y => by rw [← lie_skew, map_neg, w908106, w059037, w605519]
  have w852352 : ∀ a, (∀ b ∈ S, w059037 L a b ∈ S) → ∀ y, q (w059037 L a y) = ⁅q a, q y⁆ := fun a u y => ii (by rw [w760360 a u, w399631, w399631, h.v473848 s u])
  have w085608 : ∀ z, j (p (i z)) = i z := fun z => by rw [w367541, ← w514551, mulVec_mulVec, w221971]
  obtain ⟨f, f1⟩ : ∃ f : 𝔰 →ₗ⁅ℂ⁆ 𝔤, ∀ z, j (f z) = i z := ⟨⟨p.comp i, fun {x y} => w828903 (show j (p (i _)) = j ⁅p (i x), p (i y)⁆ by
    rw [w085608, w908106, w085608, ← w760360 _ (s.sub _ (w514551 x ▸ h.le _)), w674330])⟩, w085608⟩
  have w379032 : Function.Injective f := fun x y u => ii (by rw [← f1, u, f1])
  have ac : ∀ σ, w751243 f (p (m σ)) (⟨q (m σ), (w532452 _).2 (w399631 _ ▸ h.tor s c₀ _ (m1 σ).1)⟩ : H') := fun σ y =>
    w828903 (by rw [w908106, f1, f1, w760360 _ (c₀.1 _ (m1 σ).1).1])
  have w144888 : ∀ σ, LieAlgebra.ad ℂ 𝔤 (p (m σ)) ^ 3 = LieAlgebra.ad ℂ 𝔤 (p (m σ)) := fun σ => LinearMap.ext fun y =>
    w828903 (show j ⁅_, ⁅_, ⁅_, y⁆⁆⁆ = j ⁅_, y⁆ by simp only [w908106, (m1 σ).2])
  have w456038 : v990159 L e = (w075903 f).comap p := Submodule.ext fun y => by
    simp only [w075903, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, LieAlgebra.ad_apply, ← map_eq_zero_iff j w828903,
      ← w851291, f1]
    exact ⟨fun k z => k _ ⟨_, w514551 z⟩, fun k _ ⟨a, u⟩ => ((w399631 a).trans u) ▸ k (q a)⟩
  have w475049 : LinearMap.range e.mulVecLin = f.range.toSubmodule.map j := le_antisymm (fun _ ⟨a, u⟩ =>
    ⟨_, ⟨q a, rfl⟩, (f1 _).trans ((w399631 a).trans u)⟩) fun _ ⟨_, ⟨z, u⟩, v⟩ => ⟨i z, (w514551 z).trans ((f1 z).symm.trans ((congrArg j u).trans v))⟩
  have w303567 : ∀ A B : Submodule ℂ 𝔤, A.map j ⊔ B.comap p = (A ⊔ B).comap p := fun A B => le_antisymm (sup_le (fun _ ⟨a, u, v⟩ =>
    v ▸ Submodule.mem_comap.2 ((w630743 a).symm ▸ Submodule.mem_sup_left u)) (Submodule.comap_mono le_sup_right)) fun y u => by
      obtain ⟨a, v, d, w, t⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 u)
      exact Submodule.mem_sup.2 ⟨_, ⟨a, v, rfl⟩, y - j a, Submodule.mem_comap.2 (by
        rwa [map_sub, w630743, ← t, add_sub_cancel_left]), add_sub_cancel _ _⟩
  have w824431 : ∀ x z, (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) z).map j ≤ w784294 L (j x) z ∧
      w784294 L (j x) z ≤ (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) z).comap p := fun x z =>
    ⟨fun _ ⟨y, u, v⟩ => v ▸ w421706.2 (by rw [w851291, w630743, ← map_smul]; exact congrArg j (Module.End.mem_eigenspace_iff.1 u)),
      fun y u => Module.End.mem_eigenspace_iff.2 (by rw [← map_smul, ← w421706.1 u, w851291, w630743]; rfl)⟩
  have w353047 : ∀ x, ⨆ k : ℤ, w784294 L (j x) k = (Lie.v062926 x).comap p := fun x => le_antisymm
    (iSup_le fun k => (w824431 x k).2.trans (Submodule.comap_mono (le_iSup (fun k : ℤ => Module.End.eigenspace _ (k : ℂ)) k))) (by
      rw [← sup_bot_eq (Lie.v062926 x), ← w303567, Lie.v062926, Submodule.map_iSup]
      exact sup_le (iSup_mono fun k => (w824431 x k).1) (le_iSup_of_le 0 fun y (u : p y = 0) => w421706.2 (by simp [w851291, u])))
  have w629055 : ∀ x, w784294 L (j x) 1 = (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) 1).map j := fun x => le_antisymm (fun y u =>
    ⟨_, (w824431 x 1).2 u, by rw [← one_smul ℂ y, ← w421706.1 u, w851291, w630743]⟩) (w824431 x 1).1
  have w839076 : ∀ A B : Submodule ℂ 𝔤, A.comap p ⊓ B.map j = (A ⊓ B).map j := fun A B => Submodule.ext fun y =>
    ⟨fun ⟨u, z, v, w⟩ => ⟨z, ⟨w630743 z ▸ w ▸ Submodule.mem_comap.1 u, v⟩, w⟩, fun ⟨z, v, w⟩ =>
      ⟨w ▸ Submodule.mem_comap.2 ((w630743 z).symm ▸ v.1), z, v.2, w⟩⟩
  have w670006 : ∀ A : Submodule ℂ 𝔤, finrank ℂ (A.map j) = finrank ℂ A := fun A => (Submodule.equivMapOfInjective j w828903 A).finrank_eq.symm
  have w085402 : T.map ε.mulVecLin = H.toSubmodule.map j := le_antisymm (fun _ ⟨t, u, v⟩ => ⟨p t, (w437510 _).2 (w367541 t ▸ h₀.tor s.top c t u),
    (w367541 t).trans v⟩) fun _ ⟨x, u, v⟩ => ⟨j x, (w437510 x).1 u, (w030712 x).trans v⟩
  have n1 : ∃ x ∈ Set.range fun σ => p (m σ), x ∉ w075903 f := by
    by_contra! k
    obtain ⟨x, x1, w838305⟩ := h.ex
    have := LinearMap.congr_fun (w173738 _ ((w447472 L ℂ).comp e.mulVecLin) (fun a => congrArg (ad L ℂ) (h.w221971 a)) (fun a u y =>
      (congrArg (ad L ℂ) (h.hom s u y)).trans (w343292 _ _)) fun σ => ⟨I • 1, by simp [smul_smul], fun y => by
        rw [LinearMap.comp_apply _ _ (w059037 L _ _), mulVecLin_apply, h.v473848 s (c₀.1 _ (m1 σ).1).1, ← w399631, ← f1, ← w908106,
          LT.w860166.1 (k _ ⟨σ, rfl⟩)]
        simp⟩) x
    exact w838305 (h.w382957 s x1 fun y _ => by rw [w059037, w605519, ← x1, show ad L ℂ (e *ᵥ x) = 0 from this, zero_mulVec, neg_zero])
  have w570428 : ¬ Lie.Ab b'.A (w479701 (fun i => f (b'.e i)) (Set.range fun σ => p (m σ))) := fun a => by
    obtain ⟨t, ρ, w575353, r1, r2⟩ := w274570 w457948 b' a
    refine w575353 (LinearMap.ext fun z => w674330 z ▸ LinearMap.congr_fun (w173738 t (ρ.comp q) (fun a => congrArg ρ (by rw [← w399631, w674330]))
      (fun a u y => (congrArg ρ (w852352 a u y)).trans (r1 _ _)) fun σ => ?_) (i z))
    obtain ⟨μ, v, -⟩ := (ac σ).min (b' := b') w379032 (w144888 σ)
    exact (r2 _ μ ⟨_, ⟨σ, rfl⟩, fun k => ((ac σ).w160708 k).1.trans (by rw [v, Int.cast_smul_eq_zsmul])⟩ v).imp fun X k =>
      ⟨k.1, fun y => (k.2 _).trans (congrArg (fun z => (2 * I) • ρ z) (w852352 _ (c₀.1 _ (m1 σ).1).1 y).symm)⟩
  obtain ⟨t1, t2, -, w823203, _, ⟨σ, rfl⟩, ν, w748634, w874698, w673434, w105799⟩ := ty 𝔤 H r b 𝔰 H' r' b' f _
    (fun z => n1.elim fun x u => u.2 (LT.w860166.2 fun y => by simp [z]))
    (fun _ ⟨z, u, v⟩ => (w437510 _).2 (((congrArg j v).symm.trans (f1 z)) ▸ l ((w532452 z).1 u))) (Set.forall_mem_range.2 fun σ =>
      ⟨(w437510 _).2 (w367541 _ ▸ h₀.tor s.top c _ (l (m1 σ).1)), w144888 σ, (LieSubalgebra.mem_normalizer_iff _ _).2 fun _ ⟨z, u⟩ =>
        ⟨_, (ac σ z).symm.trans (congrArg _ u)⟩⟩) n1 w570428
  refine ⟨fun y k => ?_, t2.trans ((Submodule.equivMapOfInjective i ii H'.toSubmodule).finrank_eq.trans_le (Submodule.finrank_mono
    fun _ ⟨z, u, v⟩ => v ▸ ⟨⟨_, w514551 z⟩, (w532452 z).1 u⟩)), σ, j ν, fun a y d u v w e' w' => ?_, (w437510 ν).1 w748634, w030712 ν, ?_, ?_,
    w105799.imp (fun t => ⟨w475049.ge ⟨_, t.1, w367541 _⟩, ?_⟩) fun t => ⟨?_, w085402 ▸ (w670006 _).trans_le t.2⟩⟩
  · rw [w456038, w475049, w303567]
    exact w823203 _ fun x u => w828903 (by rw [← w851291, f1, k _ ((w532452 x).1 u) (w514551 x), map_zero])
  · obtain ⟨a, rfl⟩ : ∃ x, j x = a := ⟨p a, (w367541 a).trans u⟩
    rw [w851291] at e'
    subst e'
    rw [w851291, w630743, v576431 b t1 (fun t => (v _ ((w437510 _).1 t.2)).imp (Exists.imp fun z k => w630743 a ▸ Module.End.mem_eigenspace_iff.1
      ((w824431 _ z).2 k)) (Exists.imp fun z k => Module.End.mem_eigenspace_iff.1 ((w824431 _ z).2 k))) (mt (w437510 _).1 w) (mt (w437510 _).1 w'),
      map_zero]
  · rw [w353047, w874698, Submodule.comap_top]
  · rwa [← w367541, w629055, w456038, w475049, w839076, ← Submodule.map_inf _ w828903, w670006, w670006]
  · rw [w456038, w475049, w303567, ← t.2, ← w353047]
    refine iSup_congr fun k => Submodule.ext fun y => ?_
    rw [w421706, w421706, map_smul, w059037, w059037, w758509, smul_mulVec, inv_smul_eq_iff₀ two_ne_zero, smul_smul]
  · rw [w475049, w085402, ← Submodule.map_sup, ← t.1, ← Module.End.eigenspace_zero]
    exact le_antisymm (fun _ ⟨y, u, v⟩ => ⟨_, (w824431 ν 0).2 u, (w367541 y).trans v⟩) fun _ ⟨y, u, v⟩ =>
      ⟨_, (w824431 ν 0).1 ⟨y, u, rfl⟩, (w030712 y).trans v⟩

end w581521.w209888.R
