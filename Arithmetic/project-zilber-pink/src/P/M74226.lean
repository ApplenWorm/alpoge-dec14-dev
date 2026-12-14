module
public import P.M84332
import P.M56888
import P.M55535
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable (p : ℕ) [Fact p.Prime]
abbrev v954643 := ℕ →₀ ZMod p
abbrev w042895 := Module.Dual (ZMod p) (v954643 p)
def e (n : ℕ) : v954643 p := Finsupp.single n 1
def w864331 (n : ℕ) : w042895 p := Finsupp.lapply n
theorem w096315 {g h : v954643 p ≃ₗ[ZMod p] v954643 p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n)
    (hh : ∀ᶠ n in atTop, h (e p n) = e p n) : ∀ᶠ n in atTop, (g * h) (e p n) = e p n := by
  filter_upwards [hg, hh] with n h1 h2; show g (h (e p n)) = e p n; rw [h2, h1]
theorem w229845 {g : v954643 p ≃ₗ[ZMod p] v954643 p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := by
  filter_upwards [hg] with n h1; exact (LinearEquiv.symm_apply_eq g).2 h1.symm
def w921064 : Subgroup (v954643 p ≃ₗ[ZMod p] v954643 p) where
  carrier := {g | ∀ᶠ n in atTop, g (e p n) = e p n}
  mul_mem' := w096315 p
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' := w229845 p
def w736061 (φ : w042895 p) : Prop := φ ≠ 0 ∧ ∀ᶠ n in atTop, φ (e p n) = 0
variable {p}
abbrev w246182 (g : w921064 p) (φ : w042895 p) : w042895 p := φ ∘ₗ g.1.symm.toLinearMap
def w924615 : OnePoint (ZMod p) → v954643 p
  | OnePoint.infty => e p 1
  | (s : ZMod p) => e p 0 + s • e p 1
def w953457 : OnePoint (ZMod p) → w042895 p
  | OnePoint.infty => w864331 p 0
  | (s : ZMod p) => s • w864331 p 0 - w864331 p 1
private theorem w284896 {M : Type*} [AddCommGroup M] [Module (ZMod p) M] {f g : v954643 p →ₗ[ZMod p] M}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g := by
  refine Finsupp.lhom_ext fun n b => ?_; rw [← Finsupp.smul_single_one, map_smul, map_smul]
  exact congrArg (b • ·) (h n)
private theorem w921064.w284896 {g h : w921064 p} (H : ∀ n, g.1 (e p n) = h.1 (e p n)) : g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective
    (w357961.w080701.w284896 (f := g.1.toLinearMap) (g := h.1.toLinearMap) H))
private theorem w431021 (n : ℕ) (v : v954643 p) : w864331 p n v = v n := rfl
private theorem w467308 (g : w921064 p) (φ : w042895 p) (v) : w246182 g φ v = φ (g.1.symm v) := rfl
private theorem w333241 {g : w921064 p} {φ ψ : w042895 p} : w246182 g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v := by
  constructor
  · rintro rfl v; rw [w467308, LinearEquiv.symm_apply_apply]
  · intro h
    exact LinearMap.ext fun v => by rw [w467308, ← h, LinearEquiv.apply_symm_apply]
private theorem w972573 {g : w921064 p} {φ ψ : w042895 p} (h : ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    w246182 g φ = ψ :=
  w333241.2 fun v => LinearMap.congr_fun (w284896 (f := ψ ∘ₗ g.1.toLinearMap) (g := φ) h) v
private theorem w211850 (g h : w921064 p) (φ : w042895 p) : w246182 (g * h) φ = w246182 g (w246182 h φ) := rfl
private theorem w909590 (v : v954643 p) : ∀ᶠ n in atTop, v n = 0 := by
  have h : ∀ᶠ n in Filter.cofinite, v n = 0 := Filter.eventually_cofinite.2
    (v.support.finite_toSet.subset fun n hn => Finsupp.mem_support_iff.2 hn)
  rwa [Nat.cofinite_eq_atTop] at h
theorem v107074 (n : ℕ) : e p n ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
@[simp] theorem w049190 (i j : ℕ) : w864331 p i (e p j) = if i = j then 1 else 0 := by
  rw [w431021, e, Finsupp.single_apply]
  split_ifs <;> first | rfl | (exfalso; omega)
theorem w689043 (n : ℕ) : w736061 p (w864331 p n) := by
  refine ⟨fun h => ?_, Filter.eventually_atTop.2 ⟨n + 1, fun m hm => ?_⟩⟩
  · have := LinearMap.congr_fun h (e p n)
    simp at this
  · rw [w049190]
    split_ifs <;> first | rfl | (exfalso; omega)
theorem w736061.w246182 {φ : w042895 p} (h : w736061 p φ) (g : w921064 p) : w736061 p (w246182 g φ) := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_), ?_⟩
  · have := LinearMap.congr_fun h0 (g.1 v)
    rwa [w467308, LinearEquiv.symm_apply_apply] at this
  · filter_upwards [h.2, hg] with n h1 h2
    rw [w467308, (LinearEquiv.symm_apply_eq _).2 h2.symm, h1]
theorem w736061.smul {φ : w042895 p} (h : w736061 p φ) {c : ZMod p} (hc : c ≠ 0) : w736061 p (c • φ)
    := ⟨smul_ne_zero hc h.1, h.2.mono fun n hn => by rw [LinearMap.smul_apply, hn,
      _root_.smul_zero]⟩
private def w295734 : (Fin 2 → ZMod p) →ₗ[ZMod p] v954643 p :=
  (LinearMap.proj 1).smulRight (e p 0) + (LinearMap.proj 0).smulRight (e p 1)
private def w869962 : v954643 p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![w864331 p 1, w864331 p 0]
private theorem w799391 (x : Fin 2 → ZMod p) : w295734 x = x 1 • e p 0 + x 0 • e p 1 := rfl
private theorem w576589 (x : Fin 2 → ZMod p) : w869962 (w295734 x) = x := by
  ext i; fin_cases i <;> simp [w869962, w799391]
private theorem w095914 {n : ℕ} (hn : 2 ≤ n) : w869962 (e p n) = 0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  ext i
  fin_cases i <;> simp [w869962, h0.symm, h1.symm]
private theorem w631013 {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ZMod p) : w864331 p n (w295734 x) =
    0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [w799391, h0, h1]
private theorem w643922 (s : OnePoint (ZMod p)) : w924615 s = w295734 (w251255.rep s) := by
  induction s using OnePoint.rec <;> simp [w924615, w799391]
private theorem w843106 (s : OnePoint (ZMod p)) (v : v954643 p) :
    w953457 s v = w251255.v633096 (w251255.rep s) (w869962 v) := by
  induction s using OnePoint.rec <;> simp [w953457, w251255.v633096, w869962, w431021]
private theorem w527259 {s t : OnePoint (ZMod p)} : w953457 s (w924615 t) = 0 ↔ s = t := by
  rw [w843106, w643922, w576589, w251255.w242478]
private theorem w070581 (s : OnePoint (ZMod p)) : ∃ t, t ≠ s := by
  induction s using OnePoint.rec
  · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), OnePoint.coe_ne_infty 0⟩
  · exact ⟨OnePoint.infty, OnePoint.infty_ne_coe _⟩
theorem w888454 (s : OnePoint (ZMod p)) : w924615 s ≠ 0 := by
  intro h; obtain ⟨t, ht⟩ := w070581 s; exact ht (w527259.1 (by rw [h, map_zero]))
theorem w155416 (s : OnePoint (ZMod p)) : w736061 p (w953457 s) := by
  obtain ⟨t, ht⟩ := w070581 s
  refine ⟨fun h => ht.symm (w527259.1 (by rw [h, LinearMap.zero_apply])),
    Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩⟩
  rw [w843106, w095914 hn]; simp [w251255.v633096]
theorem w559240 {s t : OnePoint (ZMod p)} : w953457 s (w924615 t) = 0 ↔ s = t := w527259
theorem w921064.w343512 (g : w921064 p) : ∀ᶠ n in atTop, w246182 g (w864331 p n) = w864331 p n := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hg
  have hfin : ∀ᶠ n in atTop, ∀ m : Fin N, g.1 (e p m) n = 0 :=
    Filter.eventually_all.2 fun m => w909590 _
  filter_upwards [hfin, Filter.eventually_ge_atTop N] with n hn w815254
  refine w972573 fun m => ?_; rcases lt_or_ge m N with hm | hm
  · rw [w431021, (hn ⟨m, hm⟩ : g.1 (e p m) n = 0), w049190]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [hN m hm]
private theorem w921064.w314933 {n : ℕ} (v w : Fin n → v954643 p) (φ ψ : Fin n → w042895 p)
    (hφ : ∀ i, w736061 p (φ i)) (hψ : ∀ i, w736061 p (ψ i))
    (w103759 : ∀ i j, φ i (v j) = if i = j then 1 else 0) (w692660 : ∀ i j, ψ i (w j) = if i = j then 1
        else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (w536362 : ∀ i j, ψ i (v j) = 0) :
    ∃ g : w921064 p, ∀ i, g.1 (v i) = w i ∧ w357961.w080701.w246182 g (φ i) = ψ i := by
  obtain ⟨g, w247319, w801912, hfix⟩ := w251255.w314933 v w φ ψ w103759 w692660 hφw w536362
  have hmem : g ∈ w921064 p := by
    show ∀ᶠ m in atTop, g (e p m) = e p m
    filter_upwards [Filter.eventually_all.2 fun i => (hφ i).2,
      Filter.eventually_all.2 fun i => (hψ i).2] with m h1 h2
    exact hfix _ h1 h2
  exact ⟨⟨g, hmem⟩, fun i => ⟨w247319 i, LinearMap.ext fun x => w801912 i x⟩⟩
theorem w921064.w911203 {n : ℕ} (v : Fin n → v954643 p) (φ : Fin n → w042895 p)
    (hφ : ∀ i, w736061 p (φ i)) (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g : w921064 p, ∀ i : Fin n, g.1 (e p i) = v i ∧ w246182 g (w864331 p i) = φ i := by
  have w000881 : ∀ᶠ m in atTop, (∀ i, φ i (e p m) = 0) ∧ ∀ j, v j m = 0 :=
    (Filter.eventually_all.2 fun i => (hφ i).2).and
      (Filter.eventually_all.2 fun j => w909590 (v j))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 w000881
  have hδ : ∀ (a : ℕ) (i j : Fin n), w864331 p (a + i) (e p (a + j)) = if i = j then 1 else 0 := by
    intro a i j; rw [w049190]; by_cases hij : i = j <;> simp [hij, Fin.val_inj]
  have w713276 : ∀ a b, a ≠ b → w864331 p a (e p b) = 0 := fun a b h => by rw [w049190, ite_eq_right h]
  obtain ⟨g₁, hg₁⟩ := w921064.w314933 (fun i : Fin n => e p i) (fun i => e p (N + n + i))
    (fun i => w864331 p i) (fun i => w864331 p (N + n + i)) (fun _ => w689043 _)
    (fun _ => w689043 _) (by simpa using hδ 0) (hδ _)
    (fun i j => w713276 _ _ (by have := i.isLt; omega))
    (fun i j => w713276 _ _ (by have := j.isLt; omega))
  obtain ⟨g₂, hg₂⟩ := w921064.w314933 (fun i : Fin n => e p (N + n + i)) v
    (fun i => w864331 p (N + n + i)) φ (fun _ => w689043 _) hφ (hδ _) h
    (fun i j => by rw [w431021]; exact (hN _ (by omega)).2 j)
    (fun i j => (hN _ (by omega)).1 i)
  refine ⟨g₂ * g₁, fun i => ⟨?_, ?_⟩⟩
  · show g₂.1 (g₁.1 (e p i)) = v i; rw [(hg₁ i).1, (hg₂ i).1]
  · rw [w211850, (hg₁ i).2, (hg₂ i).2]
private theorem w921459 (φ : w042895 p) (N : ℕ) : ∃ ψ : w042895 p, (∀ᶠ n in atTop, ψ (e p n) = 0) ∧
    ∀ v : v954643 p, (∀ n ≥ N, v n = 0) → ψ v = φ v := by
  refine ⟨{ toFun := fun v => φ (v.filter (· < N))
            map_add' := fun v w => by rw [Finsupp.filter_add, map_add]
            map_smul' := fun c v => by rw [Finsupp.filter_smul, map_smul]; rfl },
    Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩, fun v w573381 => ?_⟩
  · show φ ((e p n).filter (· < N)) = 0
    rw [e, Finsupp.filter_single_of_neg (· < N) (show ¬ n < N by omega), map_zero]
  · show φ (v.filter (· < N)) = φ v
    rw [(Finsupp.filter_eq_self_iff _ _).2 fun x hx => ?_]; by_contra h; exact hx (w573381 x (by omega))
theorem w871280 {n : ℕ} (v : Fin n → v954643 p) (w573381 : LinearIndependent (ZMod p) v) :
    ∃ φ : Fin n → w042895 p, (∀ i, w736061 p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := w251255.w340495 v w573381
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (Filter.eventually_all.2 fun j => w909590 (v j))
  choose ψ hψ using fun i => w921459 (φ i) N
  have w637352 : ∀ i j, ψ i (v j) = if i = j then 1 else 0 := fun i j => by
    rw [(hψ i).2 _ fun m hm => hN m hm j, hφ]
  exact ⟨ψ, fun i => ⟨fun h0 => by simpa [h0] using w637352 i i, (hψ i).1⟩, w637352⟩
theorem w505824 {n : ℕ} (φ : Fin n → w042895 p) (hφ : LinearIndependent (ZMod p) φ) :
    ∃ v : Fin n → v954643 p, ∀ i j, φ i (v j) = if i = j then 1 else 0 := w251255.w306080 φ hφ
theorem w921064.w042195 {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ (g : w921064 p) (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π : Equiv.Perm (OnePoint (ZMod
        p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ w246182 g (w864331 p n) = w864331 p n) ∧
      ∀ c, (∃ r : ZMod p, r ≠ 0 ∧ g.1 (w924615 c) = r • w924615 (π c)) ∧
        ∃ r : ZMod p, r ≠ 0 ∧ w246182 g (w953457 c) = r • w953457 (π c) := by
  obtain ⟨γ, hs, ht, hu⟩ := w251255.w528816 h₁ h₂ h₃ h₁' h₂' h₃'
  let L := (Matrix.GeneralLinearGroup.toLin γ).toLinearEquiv
  obtain ⟨ρ, hρ⟩ := w251255.w541699 (K := ZMod p) (inc := w295734) (pr := w869962)
    w576589
  have w436628 : ∀ n ≥ 2, ρ L (e p n) = e p n := fun n hn => by rw [hρ, w095914 hn]; simp
  have hmem : ρ L ∈ w921064 p := show ∀ᶠ n in atTop, ρ L (e p n) = e p n from
    Filter.eventually_atTop.2 ⟨2, w436628⟩
  obtain ⟨g, hg⟩ : ∃ g : w921064 p, ∀ v, g.1 v = v + w295734 (Matrix.mulVec γ.val (w869962 v) -
      w869962 v) :=
    ⟨⟨ρ L, hmem⟩, fun v => hρ L v⟩
  have hpr : ∀ v, w869962 (g.1 v) = Matrix.mulVec γ.val (w869962 v) := fun v => by
    rw [hg, map_add, w576589]; abel
  have w557112 : γ.val.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det (Units.mul_inv γ)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  refine ⟨g, γ, MulAction.toPerm γ, hs, ht, hu, fun c => rfl, fun n hn => ⟨?_, ?_⟩, fun c => ?_⟩
  · rw [hg, w095914 hn]; simp
  · exact w333241.2 fun v => by rw [hg, map_add, w631013 hn, add_zero]
  · obtain ⟨r, hr0, hr⟩ := w251255.w722335 γ c
    refine ⟨⟨r, hr0, ?_⟩, γ.val.det⁻¹ * r, mul_ne_zero (inv_ne_zero w557112) hr0,
      w333241.2 fun v => ?_⟩
    · show g.1 (w924615 c) = r • w924615 (γ • c)
      rw [hg, w643922, w576589, hr, w643922, ← map_add, add_sub_cancel, map_smul]
    · have key : r * w953457 (γ • c) (g.1 v) = γ.val.det * w953457 c v := by
        rw [w843106, w843106, hpr, ← w251255.w176985, hr,
          w251255.w054587]
      show γ.val.det⁻¹ * r * w953457 (γ • c) (g.1 v) = w953457 c v
      rw [mul_assoc, key, inv_mul_cancel_left₀ w557112]
theorem w849438 (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ w921064 p := by
  show ∀ᶠ n in atTop, Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ (e p n) = e p n
  filter_upwards [h] with n hn; rw [e, Finsupp.domLCongr_single, hn]
def w348493 (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) : w921064 p := ⟨_, w849438 σ h⟩
theorem w285459 (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [Filter.eventually_gt_atTop (i + j)] with n hn
  exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
def w825630 (p : ℕ) [Fact p.Prime] (i j : ℕ) : w921064 p := w348493 (Equiv.swap i j) (w285459 i j)
@[simp] theorem w525421 (σ h n) : (w348493 (p := p) σ h).1 (e p n) = e p (σ n) :=
  Finsupp.domLCongr_single σ n (1 : ZMod p)
@[simp] theorem w659192 (σ h n) : w246182 (w348493 (p := p) σ h) (w864331 p n) = w864331 p (σ n) :=
  w972573 fun m => by simp only [w525421, w049190, σ.injective.eq_iff]
def w166090 (ι : ℕ ↪ ℕ) : v954643 p →ₗ[ZMod p] v954643 p := Finsupp.lmapDomain _ _ ι
def w946462 (ι : ℕ ↪ ℕ) (φ : w042895 p) : w042895 p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
def w383107 : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
@[simp] theorem w758855 (n : ℕ) : w383107 n = n + 1 := rfl
private def w801064 (ι : ℕ ↪ ℕ) : v954643 p →ₗ[ZMod p] v954643 p := Finsupp.lcomapDomain ι ι.injective
private theorem w246937 (ι : ℕ ↪ ℕ) (v : v954643 p) (n : ℕ) : w801064 ι v n = v (ι n) := rfl
private theorem v649987 (ι : ℕ ↪ ℕ) (v : v954643 p) : w801064 ι (w166090 ι v) = v := by
  ext n; rw [w246937]; exact Finsupp.mapDomain_apply_of_injective ι.injective v n
private theorem w452000 (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) : w801064 ι (e p n) = 0 := by
  ext m; rw [w246937, e, Finsupp.single_apply, ite_eq_right fun hm => h ⟨m, hm.symm⟩]; rfl
private theorem w467618 (ι : ℕ ↪ ℕ) (φ : w042895 p) (v : v954643 p) : w946462 ι φ v = φ (w801064 ι v) := rfl
private theorem w042072 (ι : ℕ ↪ ℕ) (φ : w042895 p) {n : ℕ} (h : n ∉ Set.range ι) : w946462 ι φ (e p n) = 0
    := by rw [w467618, w452000 ι h, map_zero]
private theorem w697605 (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) (v : v954643 p) : w864331 p n (w166090 ι
    v) = 0 := Finsupp.mapDomain_of_notMem_range _ _ h
private theorem w880400 (ι : ℕ ↪ ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (ι n))
    (h' : ∀ n ∉ Set.range ι, P n) : ∀ᶠ n in atTop, P n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine Filter.eventually_atTop.2 ⟨(Finset.range N).sup ι + 1, fun m hm => ?_⟩
  by_cases hr : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hr
    refine hN k (not_lt.1 fun hk => ?_)
    have := Finset.le_sup (f := (ι : ℕ → ℕ)) (Finset.mem_range.2 hk); omega
  · exact h' m hr
@[simp] theorem w331788 (ι : ℕ ↪ ℕ) (n) : w166090 ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
@[simp] theorem w404810 (ι : ℕ ↪ ℕ) (n) : w946462 ι (w864331 p n) = w864331 p (ι n) :=
  LinearMap.ext fun v => by rw [w467618, w431021, w431021, w246937]
@[simp] theorem w442896 (ι : ℕ ↪ ℕ) (φ : w042895 p) (v) : w946462 ι φ (w166090 ι v) = φ v := by
  rw [w467618, v649987]
theorem w581928 (ι : ℕ ↪ ℕ) : Function.Injective (w166090 (p := p) ι) :=
  fun v w hvw => by rw [← v649987 ι v, hvw, v649987]
theorem w736061.w946462 {φ : w042895 p} (h : w736061 p φ) (ι : ℕ ↪ ℕ) : w736061 p (w946462 ι φ) := by
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_),
    w880400 ι ?_ fun n hn => w042072 ι φ hn⟩
  · rw [← w442896 ι φ v, h0]; rfl
  · filter_upwards [h.2] with n hn
    rw [← w331788, w442896, hn]
theorem w148487 (ι : ℕ ↪ ℕ) : ∃ ρ : w921064 p →* w921064 p, ∀ g,
    (∀ v, (ρ g).1 (w166090 ι v) = w166090 ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ₀, w150613⟩ := w251255.w541699 (K := ZMod p) (inc := w166090 (p := p) ι)
    (pr := w801064 ι) (v649987 ι)
  have hfix : ∀ (g : v954643 p ≃ₗ[ZMod p] v954643 p) n, n ∉ Set.range ι → ρ₀ g (e p n) = e p n :=
    fun g n hn => by
      rw [w150613, w452000 ι hn]; simp
  have w974735 : ∀ (g : v954643 p ≃ₗ[ZMod p] v954643 p) v, ρ₀ g (w166090 ι v) = w166090 ι (g v) := fun g v => by
    rw [w150613, v649987, ← map_add, add_sub_cancel]
  have hmem : ∀ g : w921064 p, ρ₀ g.1 ∈ w921064 p := fun g => by
    have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2; show ∀ᶠ n in atTop, ρ₀ g.1 (e p n) = e p n
    refine w880400 ι ?_ fun n hn => hfix _ n hn; filter_upwards [hg] with n hn
    rw [← w331788, w974735, hn]
  exact ⟨(ρ₀.comp (w921064 p).subtype).codRestrict (w921064 p) hmem,
    fun g => ⟨fun v => w974735 g.1 v, fun n hn => hfix g.1 n hn⟩⟩
def w121142 (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : w921064 p →* w921064 p := (w148487 ι).choose
theorem w364255 (ι : ℕ ↪ ℕ) (g : w921064 p) (v) : (w121142 p ι g).1 (w166090 ι v) = w166090 ι (g.1 v) :=
  ((w148487 ι).choose_spec g).1 v
theorem w829897 (ι : ℕ ↪ ℕ) (g : w921064 p) {n} (h : n ∉ Set.range ι) : (w121142 p ι g).1 (e p n) = e p n
    := ((w148487 ι).choose_spec g).2 n h
theorem w111311 (ι : ℕ ↪ ℕ) (g : w921064 p) (φ) : w246182 (w121142 p ι g) (w946462 ι φ) = w946462 ι (w246182 g φ)
    := by
  refine w972573 fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn
    rw [← w331788, w364255, w442896, w442896, w467308, LinearEquiv.symm_apply_apply]
  · rw [w829897 ι g hn, w042072 ι _ hn, w042072 ι _ hn]
theorem w771067 (ι : ℕ ↪ ℕ) (g : w921064 p) {n} (h : n ∉ Set.range ι) :
    w246182 (w121142 p ι g) (w864331 p n) = w864331 p n := by
  refine w972573 fun m => ?_; by_cases hm : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hm; rw [← w331788, w364255, w697605 ι h, w697605 ι h]
  · rw [w829897 ι g hm]
private theorem w223273 {ι : ℕ ↪ ℕ} {g h : w921064 p} (h₁ : ∀ n, h.1 (e p (ι n)) = w166090 ι (g.1 (e p n)))
    (h₂ : ∀ n ∉ Set.range ι, h.1 (e p n) = e p n) : w121142 p ι g = h := by
  refine w921064.w284896 fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn; rw [h₁, ← w331788, w364255]
  · rw [w829897 ι g hn, h₂ n hn]
theorem w522137 (ι : ℕ ↪ ℕ) (i j) : w121142 p ι (w825630 p i j) = w825630 p (ι i) (ι j) := by
  refine w223273 (fun n => ?_) fun n hn => ?_
  · rw [w825630, w825630, w525421, w525421, w331788, ι.injective.swap_apply]
  · rw [w825630, w525421, Equiv.swap_apply_of_ne_of_ne (fun h => hn ⟨i, h.symm⟩)
      (fun h => hn ⟨j, h.symm⟩)]
private theorem w532670 {n : ℕ} : n ∉ Set.range w383107 ↔ n = 0 := by
  constructor
  · intro h
    by_contra h0; exact h ⟨n - 1, by rw [w758855]; omega⟩
  · rintro rfl ⟨k, hk⟩; rw [w758855] at hk; omega
private theorem w467003 {v : v954643 p} (h : w864331 p 0 v = 0) : w166090 w383107 (w801064 w383107 v) = v := by
  ext n; rcases n with _ | k
  · show w864331 p 0 (w166090 w383107 (w801064 w383107 v)) = w864331 p 0 v
    rw [w697605 w383107 (w532670.2 rfl), h]
  · exact Finsupp.mapDomain_apply_of_injective w383107.injective _ k
theorem w691182 (g : w921064 p) (h : g.1 (e p 0) = e p 0) (h' : w246182 g (w864331 p 0) = w864331
    p 0) :
    ∃ g', w121142 p w383107 g' = g := by
  have hk : ∀ v, w864331 p 0 (g.1 v) = w864331 p 0 v := w333241.1 h'
  have hk' : ∀ v, w864331 p 0 (g.1.symm v) = w864331 p 0 v := fun v => by
    rw [← hk, LinearEquiv.apply_symm_apply]
  have h0 : (0 : ℕ) ∉ Set.range w383107 := w532670.2 rfl
  have w974735 : ∀ v, w166090 w383107 (w801064 w383107 (g.1 (w166090 w383107 v))) = g.1 (w166090 w383107 v) := fun v =>
    w467003 (by rw [hk, w697605 w383107 h0])
  have w821551 : ∀ v, w166090 w383107 (w801064 w383107 (g.1.symm (w166090 w383107 v))) = g.1.symm (w166090 w383107 v) := fun v =>
    w467003 (by rw [hk', w697605 w383107 h0])
  let L : v954643 p ≃ₗ[ZMod p] v954643 p := LinearEquiv.ofLinearMap
    (w801064 w383107 ∘ₗ g.1.toLinearMap ∘ₗ w166090 w383107) (w801064 w383107 ∘ₗ g.1.symm.toLinearMap ∘ₗ w166090 w383107)
    (LinearMap.ext fun v => by
      simp [w821551, v649987])
    (LinearMap.ext fun v => by
      simp [w974735, v649987])
  have hmem : L ∈ w921064 p := by
    have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2; show ∀ᶠ n in atTop, L (e p n) = e p n
    filter_upwards [(Filter.tendsto_add_atTop_nat 1).eventually hg] with n hn
    show w801064 w383107 (g.1 (w166090 w383107 (e p n))) = e p n
    rw [w331788, w758855, hn, ← w758855, ← w331788, v649987]
  refine ⟨⟨L, hmem⟩, w223273 (fun n => ?_) fun n hn => ?_⟩
  · show g.1 (e p (w383107 n)) = w166090 w383107 (w801064 w383107 (g.1 (w166090 w383107 (e p n)))); rw [w974735, w331788]
  · rw [w532670.1 hn]; exact h
private theorem w747875 (ι : ℕ ↪ ℕ) (n : ℕ) :
    ∃ σ : Equiv.Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
  induction n with
  | zero => exact ⟨1, Filter.Eventually.of_forall fun _ => rfl, fun i hi => absurd hi
      (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨σ, hσ, w583788⟩ := ih; refine ⟨Equiv.swap (σ n) (ι n) * σ, ?_, fun i hi => ?_⟩
    · filter_upwards [hσ, w285459 (σ n) (ι n)] with x h1 h2
      rw [Equiv.Perm.mul_apply, h1, h2]
    · rw [Equiv.Perm.mul_apply]
      by_cases w660186 : i < n
      · rw [w583788 i w660186]
        refine Equiv.swap_apply_of_ne_of_ne ?_ (ι.injective.ne (by omega)); rw [← w583788 i w660186]
        exact σ.injective.ne (by omega)
      · obtain rfl : i = n := by omega
        exact Equiv.swap_apply_left _ _
private theorem w005884 {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : ∀ i < n, σ i = ι i) {k : ℕ}
    (hk : n ≤ k) :
    σ k ∉ Set.range ι ∨ ∃ j ≥ n, σ k = ι j := by
  by_cases h : σ k ∈ Set.range ι
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, not_lt.1 fun hjn => ?_, hj.symm⟩
    have := σ.injective (hj.symm.trans (hσ j hjn).symm); omega
  · exact Or.inl h
private theorem w271947 {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hfin) (hσ : ∀ i < n, σ i = ι i)
    {v : v954643 p}
    (w573381 : ∀ m ≥ n, v m = 0) : (w348493 σ hfin).1 v = w166090 ι v := by
  have hsupp : ∀ m ∈ v.support, m < n := fun m hm => by
    by_contra h; exact (Finsupp.mem_support_iff.1 hm) (w573381 m (by omega))
  have hv' : v = v.sum fun m c => c • e p m :=
    (Finsupp.sum_single v).symm.trans (by simp only [e, Finsupp.smul_single_one])
  rw [hv', Finsupp.sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_smul, map_smul, w525421, w331788, hσ m (hsupp m hm)]
theorem w435568 (ι : ℕ ↪ ℕ) : ∃ c : ℕ → w921064 p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = w166090 ι v) ∧
    (∀ φ, w736061 p φ → ∀ᶠ n in atTop, w246182 (c n) φ = w946462 ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n * g * (c n)⁻¹ = w121142 p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ w246182 (c n) (w864331 p (f n)) = w864331 p m := by
  choose σ w891304 hσ using w747875 ι
  have hinv : ∀ n x, (w348493 (p := p) (σ n) (w891304 n))⁻¹.1 (e p x) = e p ((σ n).symm x) := by
    intro n x; show (w348493 (σ n) (w891304 n)).1.symm (e p x) = _
    rw [LinearEquiv.symm_apply_eq, w525421, Equiv.apply_symm_apply]
  have w965006 : ∀ n x, x < n → (σ n).symm (ι x) = x := fun n x hx => by
    rw [← hσ n x hx, Equiv.symm_apply_apply]
  have hout : ∀ n m, m ∉ Set.range ι → n ≤ (σ n).symm m := fun n m hm => by
    by_contra hk; have := hσ n _ (not_le.1 hk)
    rw [Equiv.apply_symm_apply] at this; exact hm ⟨_, this.symm⟩
  refine ⟨fun n => w348493 (σ n) (w891304 n), fun v => ?_, fun φ hφ => ?_, fun g => ?_, fun m hm => ?_⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (w909590 v)
    exact Filter.eventually_atTop.2
      ⟨N, fun n hn => w271947 (w891304 n) (hσ n) fun m hm => hN m (by omega)⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hφ.2
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => w972573 fun m => ?_⟩; rw [w525421]
    by_cases hm : m < n
    · rw [hσ n m hm, ← w331788, w442896]
    · rcases w005884 (hσ n) (not_lt.1 hm) with h | ⟨j, hj, h⟩
      · rw [w042072 ι φ h, hN m (by omega)]
      · rw [h, ← w331788, w442896, hN m (by omega), hN j (by omega)]
  · have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hg
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
      (Filter.eventually_all.2 fun k : Fin N => w909590 (g.1 (e p k)))
    filter_upwards [Filter.eventually_ge_atTop (N + M)] with n hn
    have hsupp : ∀ m < n, ∀ x ≥ n, g.1 (e p m) x = 0 := fun m hm x hx => by
      rcases lt_or_ge m N with hmN | hmN
      · exact (hM x (by omega) ⟨m, hmN⟩ : g.1 (e p m) x = 0)
      · rw [hN m hmN, e, Finsupp.single_apply]
        split_ifs <;> first | rfl | (exfalso; omega)
    refine (w223273 (fun m => ?_) fun m hm => ?_).symm
    · show (w348493 (σ n) (w891304 n)).1 (g.1 ((w348493 (σ n) (w891304 n))⁻¹.1 (e p (ι m)))) =
        w166090 ι (g.1 (e p m))
      rw [hinv]; by_cases hm : m < n
      · rw [w965006 n m hm]; exact w271947 (w891304 n) (hσ n) (hsupp m hm)
      · have hk : n ≤ (σ n).symm (ι m) := by
          by_contra hk; have := hσ n _ (not_le.1 hk); rw [Equiv.apply_symm_apply] at this
          have := ι.injective this; omega
        rw [hN ((σ n).symm (ι m)) (by omega), w525421, Equiv.apply_symm_apply, hN m (by omega),
            w331788]
    · show (w348493 (σ n) (w891304 n)).1 (g.1 ((w348493 (σ n) (w891304 n))⁻¹.1 (e p m))) = e p m
      have := hout n m hm; rw [hinv, hN ((σ n).symm m) (by omega), w525421, Equiv.apply_symm_apply]
  · refine ⟨fun n => (σ n).symm m, Filter.tendsto_atTop_mono (fun n => hout n m hm)
      Filter.tendsto_id,
      fun n => ⟨?_, ?_⟩⟩
    · rw [w525421, Equiv.apply_symm_apply]
    · rw [w659192, Equiv.apply_symm_apply]
def w814820 (u : v954643 p) : w042895 p := Finsupp.linearCombination (ZMod p) u
private theorem w504476 (u : v954643 p) (n : ℕ) : w814820 u (e p n) = u n := by
  show Finsupp.linearCombination (ZMod p) u (Finsupp.single n 1) = u n
  rw [Finsupp.linearCombination_single, one_smul]
private theorem w986985 : Function.Injective (w814820 (p := p)) := by
  intro u w h; refine Finsupp.ext fun n => ?_; have := LinearMap.congr_fun h (e p n)
  rwa [w504476, w504476] at this
private theorem w518962 : w814820 (0 : v954643 p) = 0 := w284896 fun n => by simp [w504476]
private theorem w998993 {φ : w042895 p} (h : ∀ᶠ n in atTop, φ (e p n) = 0) : ∃ u, w814820 u =
    φ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨Finsupp.ofSupportFinite (fun n => φ (e p n))
    ((Set.finite_Iio N).subset fun n hn => ?_), w284896 fun n => ?_⟩
  · by_contra h'
    exact hn (hN n (by simpa using h'))
  · rw [w504476]; rfl
theorem w856595 (φ : w042895 p) : ∃ u : v954643 p, w736061 p φ → w814820 u = φ := by
  by_cases h : w736061 p φ
  · obtain ⟨u, hu⟩ := w998993 h.2; exact ⟨u, fun _ => hu⟩
  · exact ⟨0, fun h' => absurd h' h⟩
def w603502 (φ : w042895 p) : v954643 p := (w856595 φ).choose
theorem w520297 {φ : w042895 p} (h : w736061 p φ) : w814820 (w603502 φ) = φ :=
  (w856595 φ).choose_spec h
theorem w883922 {u : v954643 p} (h : u ≠ 0) : w736061 p (w814820 u) := by
  refine ⟨fun h0 => h (w986985 (h0.trans w518962.symm)), ?_⟩
  exact (w909590 u).mono fun n hn => by rw [w504476, hn]
theorem w404512 {u : v954643 p} (h : u ≠ 0) : w603502 (w814820 u) = u :=
  w986985 (w520297 (w883922 h))
theorem w420937 {φ : w042895 p} (h : w736061 p φ) : w603502 φ ≠ 0 :=
  fun h0 => h.1 (by rw [← w520297 h, h0, w518962])
theorem w310011 (u v : v954643 p) : w814820 (u + v) = w814820 u + w814820 v :=
  w284896 fun n => by
    rw [LinearMap.add_apply, w504476, w504476, w504476, Finsupp.add_apply]
theorem w806892 (c : ZMod p) (u : v954643 p) : w814820 (c • u) = c • w814820 u :=
  w284896 fun n => by
    rw [LinearMap.smul_apply, w504476, w504476, Finsupp.smul_apply]
@[simp] theorem w836425 (n) : w814820 (e p n) = w864331 p n :=
  w284896 fun m => by rw [w504476, w049190, e, Finsupp.single_apply]
private def w928140 : v954643 p →ₗ[ZMod p] w042895 p where
  toFun := w814820
  map_add' := w310011
  map_smul' := w806892
theorem w232550 (u v : v954643 p) : w814820 u v = w814820 v u := by
  refine LinearMap.congr_fun
    (w284896 (f := w814820 u) (g := LinearMap.applyₗ u ∘ₗ w928140) fun n => ?_) v
  rw [w504476]; show u n = w814820 (e p n) u; rw [w836425, w431021]
@[simp] theorem w601462 (n) : w603502 (w864331 p n) = e p n := by
  rw [← w836425, w404512 (v107074 n)]
theorem w216030 (ι : ℕ ↪ ℕ) (u : v954643 p) : w814820 (w166090 ι u) = w946462 ι (w814820 u) := by
  refine w284896 fun m => ?_; rw [w504476]; by_cases hm : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hm
    rw [← w331788, w442896, w504476]; exact Finsupp.mapDomain_apply_of_injective ι.injective u k
  · rw [w042072 ι _ hm]; exact w697605 ι hm u
private theorem w364733 (g : w921064 p) :
    ∃ T : v954643 p →ₗ[ZMod p] v954643 p, ∀ v, w814820 (T v) = w246182 g (w814820 v) := by
  let T : v954643 p →ₗ[ZMod p] v954643 p :=
    Finsupp.linearCombination (ZMod p) fun n => w603502 (w246182 g (w864331 p n))
  have key : w928140 ∘ₗ T = g.1.symm.toLinearMap.dualMap ∘ₗ w928140 := w284896 fun n => by
    show w814820 (T (e p n)) = w246182 g (w814820 (e p n))
    have hT : T (e p n) = w603502 (w246182 g (w864331 p n)) := by
      simp only [T, e, Finsupp.linearCombination_single, one_smul]
    rw [hT, w520297 ((w689043 n).w246182 g), w836425]
  exact ⟨T, fun v => LinearMap.congr_fun key v⟩
theorem w734311 : ∃ τ : w921064 p →* w921064 p, ∀ g u, w246182 (τ g) (w814820 u) = w814820 (g.1 u) := by
  choose T hT using fun g : w921064 p => w364733 g
  have w249976 : ∀ g v w, w814820 v = w246182 g (w814820 w) → T g w = v := fun g v w h =>
    w986985 ((hT g w).trans h.symm)
  have hmul : ∀ g h v, T (g * h) v = T g (T h v) := fun g h v =>
    w249976 _ _ _ (by rw [hT, hT, w211850])
  have w313712 : ∀ v, T 1 v = v := fun v => w249976 1 v v (LinearMap.ext fun _ => rfl)
  let E : w921064 p → (v954643 p ≃ₗ[ZMod p] v954643 p) := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← hmul, mul_inv_cancel, w313712, LinearMap.id_apply])
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← hmul, inv_mul_cancel, w313712, LinearMap.id_apply])
  have hmem : ∀ g, E g ∈ w921064 p := fun g => by
    show ∀ᶠ n in atTop, T g (e p n) = e p n; filter_upwards [w921064.w343512 g] with n hn
    exact w249976 _ _ _ (by rw [w836425, hn])
  refine ⟨{ toFun := fun g => ⟨E g, hmem g⟩
            map_one' := Subtype.ext (LinearEquiv.ext fun v => w313712 v)
            map_mul' := fun g h => Subtype.ext (LinearEquiv.ext fun v => hmul g h v) },
    fun g u => w333241.2 fun w => ?_⟩
  show w814820 (g.1 u) (T g w) = w814820 u w
  rw [w232550, hT, w467308, LinearEquiv.symm_apply_apply, w232550]
def v918804 (p : ℕ) [Fact p.Prime] : w921064 p →* w921064 p := w734311.choose
theorem w272574 (g : w921064 p) (u) : w246182 (v918804 p g) (w814820 u) = w814820 (g.1 u) :=
  w734311.choose_spec g u
private theorem w883710 (g : w921064 p) (v) : w814820 ((v918804 p g).1 v) = w246182 g (w814820 v) := by
  refine LinearMap.ext fun w => ?_; have := w333241.1 (w272574 g (g.1.symm w)) v
  rw [LinearEquiv.apply_symm_apply] at this; rw [w232550, this, w232550, w467308]
private theorem w604224 {g h : w921064 p} (H : ∀ n, w246182 g (w864331 p n) = w814820 (h.1 (e p n))) : v918804 p
    g = h := by
  refine w921064.w284896 fun n => w986985 ?_; rw [w883710, w836425, H]
theorem w867115 (g : w921064 p) : v918804 p (v918804 p g) = g := w604224 fun n => by rw [← w836425, w272574]
theorem w610687 (g : w921064 p) {φ} (h : w736061 p φ) : (v918804 p g).1 (w603502 φ) = w603502 (w246182 g φ) :=
  w986985 (by rw [w883710, w520297 h, w520297 (h.w246182 g)])
theorem w735135 (ι : ℕ ↪ ℕ) (g : w921064 p) : v918804 p (w121142 p ι g) = w121142 p ι (v918804 p g) := by
  refine w604224 fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn
    rw [← w404810, w111311, ← w331788, w364255, w216030, w883710, w836425]
  · rw [w771067 ι g hn, w829897 ι _ hn, w836425]
end w357961.w080701
