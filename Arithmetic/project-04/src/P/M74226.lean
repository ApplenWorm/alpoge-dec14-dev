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
  filter_upwards [hg, hh] with n h₁ h₂
  simp [LinearEquiv.mul_apply, h₁, h₂]
theorem w229845 {g : v954643 p ≃ₗ[ZMod p] v954643 p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := by
  filter_upwards [hg] with n h₁
  exact g.symm_apply_eq.2 h₁.symm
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
    (h : ∀ n, f (e p n) = g (e p n)) : f = g :=
  Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

private theorem w921064.w284896 {g h : w921064 p} (H : ∀ n, g.1 (e p n) = h.1 (e p n)) : g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective (w357961.w080701.w284896 H))

private theorem w431021 (n : ℕ) (v : v954643 p) : w864331 p n v = v n := rfl

private theorem w467308 (g : w921064 p) (φ : w042895 p) (v : v954643 p) : w246182 g φ v = φ (g.1.symm v) := rfl

private theorem w333241 {g : w921064 p} {φ ψ : w042895 p} : w246182 g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v := by
  constructor
  · rintro rfl v
    rw [w467308, LinearEquiv.symm_apply_apply]
  · intro h
    refine LinearMap.ext fun v => ?_
    rw [w467308, ← h, LinearEquiv.apply_symm_apply]

private theorem w972573 {g : w921064 p} {φ ψ : w042895 p} (h : ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    w246182 g φ = ψ :=
  w333241.2 (LinearMap.congr_fun (w284896 (f := ψ ∘ₗ g.1.toLinearMap) (g := φ) h))

private theorem w211850 (g h : w921064 p) (φ : w042895 p) : w246182 (g * h) φ = w246182 g (w246182 h φ) := rfl

private theorem w909590 (v : v954643 p) : ∀ᶠ n in atTop, v n = 0 := by
  obtain ⟨N, hN⟩ := v.support.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  exact Finsupp.notMem_support_iff.1 fun h => (hN h).not_gt hn

theorem v107074 (n : ℕ) : e p n ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
@[simp] theorem w049190 (i j : ℕ) : w864331 p i (e p j) = if i = j then 1 else 0 := by
  simp [w864331, e, Finsupp.single_apply, eq_comm]
theorem w689043 (n : ℕ) : w736061 p (w864331 p n) := by
  refine ⟨fun h => by simpa using LinearMap.congr_fun h (e p n), ?_⟩
  filter_upwards [eventually_gt_atTop n] with m hm
  simp [hm.ne]
theorem w736061.w246182 {φ : w042895 p} (h : w736061 p φ) (g : w921064 p) : w736061 p (w246182 g φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => (w333241.1 h₀ v).symm), ?_⟩
  filter_upwards [h.2, w229845 p g.2] with n h₁ h₂
  rw [w467308, show g.1.symm (e p n) = e p n from h₂, h₁]
theorem w736061.smul {φ : w042895 p} (h : w736061 p φ) {c : ZMod p} (hc : c ≠ 0) : w736061 p (c • φ) := by
  refine ⟨smul_ne_zero hc h.1, ?_⟩
  filter_upwards [h.2] with n hn
  rw [LinearMap.smul_apply, hn, _root_.smul_zero]

private def w295734 : (Fin 2 → ZMod p) →ₗ[ZMod p] v954643 p :=
  (LinearMap.proj 1).smulRight (e p 0) + (LinearMap.proj 0).smulRight (e p 1)
private def w869962 : v954643 p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![w864331 p 1, w864331 p 0]

private theorem w799391 (x : Fin 2 → ZMod p) : w295734 x = x 1 • e p 0 + x 0 • e p 1 := rfl

private theorem w576589 (x : Fin 2 → ZMod p) : w869962 (w295734 x) = x := by
  ext i
  fin_cases i <;> simp [w869962, w799391]

private theorem w095914 {n : ℕ} (hn : 2 ≤ n) : w869962 (e p n) = 0 := by
  ext i
  fin_cases i <;> simp [w869962] <;> omega

private theorem w631013 {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ZMod p) : w864331 p n (w295734 x) = 0 := by
  have h₀ : n ≠ 0 := by omega
  have h₁ : n ≠ 1 := by omega
  simp [w799391, h₀, h₁]

private theorem w643922 (s : OnePoint (ZMod p)) : w924615 s = w295734 (w251255.rep s) := by
  induction s using OnePoint.rec
  · change e p 1 = _
    simp [w799391]
  · rename_i s
    change e p 0 + s • e p 1 = _
    simp [w799391]

private theorem w843106 (s : OnePoint (ZMod p)) (v : v954643 p) :
    w953457 s v = w251255.v633096 (w251255.rep s) (w869962 v) := by
  induction s using OnePoint.rec
  · change w864331 p 0 v = _
    simp [w869962, w251255.v633096]
  · rename_i s
    change (s • w864331 p 0 - w864331 p 1) v = _
    simp [w869962, w251255.v633096]

private theorem w527259 {s t : OnePoint (ZMod p)} : w953457 s (w924615 t) = 0 ↔ s = t := by
  rw [w843106, w643922, w576589, w251255.w242478]

private theorem w070581 (s : OnePoint (ZMod p)) : ∃ t, t ≠ s := by
  induction s using OnePoint.rec
  · exact ⟨_, OnePoint.coe_ne_infty 0⟩
  · exact ⟨_, OnePoint.infty_ne_coe _⟩

theorem w888454 (s : OnePoint (ZMod p)) : w924615 s ≠ 0 := by
  obtain ⟨t, ht⟩ := w070581 s
  exact fun h => ht (w527259.1 (by rw [h, map_zero]))
theorem w155416 (s : OnePoint (ZMod p)) : w736061 p (w953457 s) := by
  obtain ⟨t, ht⟩ := w070581 s
  refine ⟨fun h => ht (w527259.1 (by rw [h, LinearMap.zero_apply])).symm, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp [w843106, w095914 hn, w251255.v633096]
theorem w559240 {s t : OnePoint (ZMod p)} : w953457 s (w924615 t) = 0 ↔ s = t := w527259
theorem w921064.w343512 (g : w921064 p) : ∀ᶠ n in atTop, w246182 g (w864331 p n) = w864331 p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  have hsupp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, g.1 (e p i) n = 0 :=
    (Finset.eventually_all _).2 fun i _ => w909590 _
  filter_upwards [hsupp, eventually_ge_atTop N] with n hn w815254
  refine w972573 fun i => ?_
  rcases lt_or_ge i N with hi | hi
  · rw [w431021, hn i (Finset.mem_range.2 hi), w049190, ite_eq_right (by omega)]
  · rw [hN i hi]

private theorem w921064.w314933 {n : ℕ} (v w : Fin n → v954643 p) (φ ψ : Fin n → w042895 p)
    (hφ : ∀ i, w736061 p (φ i)) (hψ : ∀ i, w736061 p (ψ i))
    (w103759 : ∀ i j, φ i (v j) = if i = j then 1 else 0) (w692660 : ∀ i j, ψ i (w j) = if i = j then 1 else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (w536362 : ∀ i j, ψ i (v j) = 0) :
    ∃ g : w921064 p, ∀ i, g.1 (v i) = w i ∧ w357961.w080701.w246182 g (φ i) = ψ i := by
  obtain ⟨g, h₁, h₂, h₃⟩ := w251255.w314933 v w φ ψ w103759 w692660 hφw w536362
  refine ⟨⟨g, ?_⟩, fun i => ⟨h₁ i, LinearMap.ext (h₂ i)⟩⟩
  have := (eventually_all.2 fun i => (hφ i).2).and (eventually_all.2 fun i => (hψ i).2)
  exact this.mono fun m hm => h₃ _ hm.1 hm.2

theorem w921064.w911203 {n : ℕ} (v : Fin n → v954643 p) (φ : Fin n → w042895 p) (hφ : ∀ i, w736061 p (φ i))
    (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g : w921064 p, ∀ i : Fin n, g.1 (e p i) = v i ∧ w246182 g (w864331 p i) = φ i := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((eventually_all.2 fun i => (hφ i).2).and
    (eventually_all.2 fun i => w909590 (v i))).and (eventually_ge_atTop n))
  have hnN : n ≤ N := (hN N le_rfl).2
  have w965006 : ∀ i j : Fin n, w864331 p (N + i) (e p (N + j)) = if i = j then 1 else 0 := fun i j => by
    simp [Fin.ext_iff]
  obtain ⟨g₁, hg₁⟩ := w921064.w314933 (fun i : Fin n => e p i) (fun i => e p (N + i))
    (fun i => w864331 p i) (fun i => w864331 p (N + i)) (fun i => w689043 _) (fun i => w689043 _)
    (fun i j => by simp [Fin.ext_iff]) w965006
    (fun i j => by rw [w049190, ite_eq_right (by omega)]) (fun i j => by rw [w049190, ite_eq_right (by omega)])
  obtain ⟨g₂, hg₂⟩ := w921064.w314933 (fun i : Fin n => e p (N + i)) v (fun i => w864331 p (N + i)) φ
    (fun i => w689043 _) hφ w965006 h (fun i j => (hN _ (Nat.le_add_right N i)).1.2 j)
    (fun i j => (hN _ (Nat.le_add_right N j)).1.1 i)
  refine ⟨g₂ * g₁, fun i => ⟨?_, ?_⟩⟩
  · exact (congrArg g₂.1 (hg₁ i).1).trans (hg₂ i).1
  · rw [w211850, (hg₁ i).2, (hg₂ i).2]

private theorem w921459 (φ : w042895 p) (N : ℕ) : ∃ ψ : w042895 p, (∀ᶠ n in atTop, ψ (e p n) = 0) ∧
    ∀ v : v954643 p, (∀ n ≥ N, v n = 0) → ψ v = φ v := by
  refine ⟨Finsupp.linearCombination (ZMod p) fun n => if n < N then φ (e p n) else 0, ?_, fun v w573381 => ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    simp [e, hn.not_gt]
  · have hφ : φ = Finsupp.linearCombination (ZMod p) fun n => φ (e p n) := w284896 fun n => by simp [e]
    rw [hφ, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    rw [ite_eq_left (lt_of_not_ge fun h => Finsupp.mem_support_iff.1 hn (w573381 n h)), ← hφ]

theorem w871280 {n : ℕ} (v : Fin n → v954643 p) (w573381 : LinearIndependent (ZMod p) v) :
    ∃ φ : Fin n → w042895 p, (∀ i, w736061 p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := w251255.w340495 v w573381
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i => w909590 (v i))
  choose ψ hfin hψ using fun i => w921459 (φ i) N
  have w637352 : ∀ i j, ψ i (v j) = if i = j then 1 else 0 := fun i j =>
    (hψ i (v j) fun m hm => hN m hm j).trans (hφ i j)
  exact ⟨ψ, fun i => ⟨fun h => by simpa [h] using w637352 i i, hfin i⟩, w637352⟩
theorem w505824 {n : ℕ} (φ : Fin n → w042895 p) (hφ : LinearIndependent (ZMod p) φ) :
    ∃ v : Fin n → v954643 p, ∀ i j, φ i (v j) = if i = j then 1 else 0 := w251255.w306080 φ hφ
theorem w921064.w042195 {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ (g : w921064 p) (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π : Equiv.Perm (OnePoint (ZMod p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ w246182 g (w864331 p n) = w864331 p n) ∧
      ∀ c, (∃ r : ZMod p, r ≠ 0 ∧ g.1 (w924615 c) = r • w924615 (π c)) ∧
        ∃ r : ZMod p, r ≠ 0 ∧ w246182 g (w953457 c) = r • w953457 (π c) := by
  obtain ⟨γ, hs, ht, hu⟩ := w251255.w528816 h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨ρ, hρ⟩ := w251255.w541699 (w576589 (p := p))
  let A := Matrix.GeneralLinearGroup.toLin γ |>.toLinearEquiv
  have hA : ∀ v, ρ A v = v + w295734 (γ.val.mulVec (w869962 v) - w869962 v) := hρ A
  have hfix : ∀ n ≥ 2, ρ A (e p n) = e p n := fun n hn => by simp [hA, w095914 hn]
  have hpr : ∀ v, w869962 (ρ A v) = γ.val.mulVec (w869962 v) := fun v => by
    rw [hA, map_add, w576589, add_sub_cancel]
  refine ⟨⟨ρ A, (eventually_ge_atTop 2).mono hfix⟩, γ, MulAction.toPerm γ, hs, ht, hu, fun c => rfl,
    fun n hn => ⟨hfix n hn, w333241.2 fun v => ?_⟩, fun c => ?_⟩
  · change w864331 p n (ρ A v) = _
    rw [hA, map_add, w631013 hn, add_zero]
  obtain ⟨r, hr, hγ⟩ := w251255.w722335 γ c
  have w557112 : γ.val.det ≠ 0 := γ.det_ne_zero
  refine ⟨⟨r, hr, ?_⟩, r / γ.val.det, div_ne_zero hr w557112, w333241.2 fun v => ?_⟩
  · change ρ A (w924615 c) = r • w924615 (γ • c)
    rw [hA, w643922, w643922, w576589, map_sub, add_sub_cancel, hγ, _root_.map_smul]
  · change (r / γ.val.det) * w953457 (γ • c) (ρ A v) = _
    have := w251255.w176985 γ.val (w251255.rep c) (w869962 v)
    rw [hγ, w251255.w054587] at this
    rw [w843106, w843106, hpr, div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ w557112]

theorem w849438 (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ w921064 p := by
  filter_upwards [h] with n hn
  simp [e, hn]
def w348493 (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) : w921064 p := ⟨_, w849438 σ h⟩
theorem w285459 (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'
def w825630 (p : ℕ) [Fact p.Prime] (i j : ℕ) : w921064 p := w348493 (Equiv.swap i j) (w285459 i j)
@[simp] theorem w525421 (σ h n) : (w348493 (p := p) σ h).1 (e p n) = e p (σ n) := by
  simp [w348493, e]
@[simp] theorem w659192 (σ h n) : w246182 (w348493 (p := p) σ h) (w864331 p n) = w864331 p (σ n) :=
  w972573 fun m => by simp

def w166090 (ι : ℕ ↪ ℕ) : v954643 p →ₗ[ZMod p] v954643 p := Finsupp.lmapDomain _ _ ι
def w946462 (ι : ℕ ↪ ℕ) (φ : w042895 p) : w042895 p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
def w383107 : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
@[simp] theorem w758855 (n : ℕ) : w383107 n = n + 1 := rfl
private def w801064 (ι : ℕ ↪ ℕ) : v954643 p →ₗ[ZMod p] v954643 p := Finsupp.lcomapDomain ι ι.injective

private theorem w246937 (ι : ℕ ↪ ℕ) (v : v954643 p) (n : ℕ) : w801064 ι v n = v (ι n) := rfl

private theorem v649987 (ι : ℕ ↪ ℕ) (v : v954643 p) : w801064 ι (w166090 ι v) = v :=
  Finsupp.ext fun n => Finsupp.mapDomain_apply_of_injective ι.injective v n

private theorem w452000 (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) : w801064 ι (e p n) = 0 :=
  Finsupp.ext fun m => Finsupp.single_eq_of_ne fun hm => h ⟨m, hm⟩

private theorem w467618 (ι : ℕ ↪ ℕ) (φ : w042895 p) (v : v954643 p) : w946462 ι φ v = φ (w801064 ι v) := rfl

private theorem w042072 (ι : ℕ ↪ ℕ) (φ : w042895 p) {n : ℕ} (h : n ∉ Set.range ι) : w946462 ι φ (e p n) = 0 := by
  rw [w467618, w452000 ι h, map_zero]

private theorem w697605 (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) (v : v954643 p) : w864331 p n (w166090 ι v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v n h

private theorem w880400 (ι : ℕ ↪ ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (ι n))
    (h' : ∀ n ∉ Set.range ι, P n) : ∀ᶠ n in atTop, P n := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h ⊢
  refine (h.image ι).subset fun n hn => ?_
  obtain ⟨m, rfl⟩ : n ∈ Set.range ι := by_contra fun hr => hn (h' n hr)
  exact ⟨m, hn, rfl⟩

@[simp] theorem w331788 (ι : ℕ ↪ ℕ) (n) : w166090 ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
@[simp] theorem w404810 (ι : ℕ ↪ ℕ) (n) : w946462 ι (w864331 p n) = w864331 p (ι n) :=
  LinearMap.ext fun v => w246937 ι v n
@[simp] theorem w442896 (ι : ℕ ↪ ℕ) (φ : w042895 p) (v) : w946462 ι φ (w166090 ι v) = φ v := by
  rw [w467618, v649987]
theorem w581928 (ι : ℕ ↪ ℕ) : Function.Injective (w166090 (p := p) ι) :=
  Function.LeftInverse.injective (v649987 ι)
theorem w736061.w946462 {φ : w042895 p} (h : w736061 p φ) (ι : ℕ ↪ ℕ) : w736061 p (w946462 ι φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => ?_), w880400 ι ?_ fun n hn => w042072 ι φ hn⟩
  · rw [← w442896 ι φ v, h₀, LinearMap.zero_apply, LinearMap.zero_apply]
  · filter_upwards [h.2] with n hn
    rw [← w331788, w442896, hn]
theorem w148487 (ι : ℕ ↪ ℕ) : ∃ ρ : w921064 p →* w921064 p, ∀ g,
    (∀ v, (ρ g).1 (w166090 ι v) = w166090 ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ, hρ⟩ := w251255.w541699 (v649987 (p := p) ι)
  have w974735 : ∀ g v, ρ g (w166090 ι v) = w166090 ι (g v) := fun g v => by
    rw [hρ, v649987, map_sub, add_sub_cancel]
  have hout : ∀ g, ∀ n ∉ Set.range ι, ρ g (e p n) = e p n := fun g n hn => by
    simp [hρ, w452000 ι hn]
  have hmem : ∀ g : w921064 p, ρ g.1 ∈ w921064 p := fun g => by
    refine w880400 ι (P := fun n => ρ g.1 (e p n) = e p n) ?_ (hout g.1)
    filter_upwards [g.2] with n hn
    rw [← w331788, w974735, hn]
  exact ⟨(ρ.comp (w921064 p).subtype).codRestrict _ hmem, fun g => ⟨w974735 g.1, hout g.1⟩⟩
def w121142 (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : w921064 p →* w921064 p := (w148487 ι).choose
theorem w364255 (ι : ℕ ↪ ℕ) (g : w921064 p) (v) : (w121142 p ι g).1 (w166090 ι v) = w166090 ι (g.1 v) :=
  ((w148487 ι).choose_spec g).1 v
theorem w829897 (ι : ℕ ↪ ℕ) (g : w921064 p) {n} (h : n ∉ Set.range ι) : (w121142 p ι g).1 (e p n) = e p n :=
  ((w148487 ι).choose_spec g).2 n h
theorem w111311 (ι : ℕ ↪ ℕ) (g : w921064 p) (φ) : w246182 (w121142 p ι g) (w946462 ι φ) = w946462 ι (w246182 g φ) := by
  refine w972573 fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← w331788, w364255, w442896, w442896, w467308, LinearEquiv.symm_apply_apply]
  · rw [w829897 ι g h, w042072 ι _ h, w042072 ι _ h]
theorem w771067 (ι : ℕ ↪ ℕ) (g : w921064 p) {n} (h : n ∉ Set.range ι) :
    w246182 (w121142 p ι g) (w864331 p n) = w864331 p n := by
  refine w972573 fun m => ?_
  by_cases hm : m ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hm
    rw [← w331788, w364255, w697605 ι h, w697605 ι h]
  · rw [w829897 ι g hm]
private theorem w223273 {ι : ℕ ↪ ℕ} {g h : w921064 p} (h₁ : ∀ n, h.1 (e p (ι n)) = w166090 ι (g.1 (e p n)))
    (h₂ : ∀ n ∉ Set.range ι, h.1 (e p n) = e p n) : w121142 p ι g = h := by
  refine w921064.w284896 fun n => ?_
  by_cases hn : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hn
    rw [h₁, ← w331788, w364255]
  · rw [h₂ n hn, w829897 ι g hn]
theorem w522137 (ι : ℕ ↪ ℕ) (i j) : w121142 p ι (w825630 p i j) = w825630 p (ι i) (ι j) := by
  refine w223273 (fun n => ?_) fun n hn => ?_
  · rw [w825630, w825630, w525421, w525421, w331788, ι.injective.swap_apply]
  · rw [w825630, w525421, Equiv.swap_apply_of_ne_of_ne (fun h => hn ⟨i, h.symm⟩) fun h => hn ⟨j, h.symm⟩]

private theorem w532670 {n : ℕ} : n ∉ Set.range w383107 ↔ n = 0 := by
  cases n <;> simp

private theorem w467003 {v : v954643 p} (h : w864331 p 0 v = 0) : w166090 w383107 (w801064 w383107 v) = v := by
  ext n
  cases n with
  | zero => exact (w697605 w383107 (w532670.2 rfl) _).trans h.symm
  | succ n => exact DFunLike.congr_fun (v649987 w383107 (w801064 w383107 v)) n

theorem w691182 (g : w921064 p) (h : g.1 (e p 0) = e p 0) (h' : w246182 g (w864331 p 0) = w864331 p 0) :
    ∃ g', w121142 p w383107 g' = g := by
  have h0 : ∀ v, w864331 p 0 (w166090 w383107 v) = 0 := w697605 w383107 (w532670.2 rfl)
  have hg : ∀ v, w166090 w383107 (w801064 w383107 (g.1 (w166090 w383107 v))) = g.1 (w166090 w383107 v) := fun v =>
    w467003 ((w333241.1 h' _).trans (h0 v))
  have hg' : ∀ v, w166090 w383107 (w801064 w383107 (g.1.symm (w166090 w383107 v))) = g.1.symm (w166090 w383107 v) := fun v =>
    w467003 ((LinearMap.congr_fun h' _).trans (h0 v))
  let A : v954643 p ≃ₗ[ZMod p] v954643 p := LinearEquiv.ofLinearMap (w801064 w383107 ∘ₗ g.1.toLinearMap ∘ₗ w166090 w383107)
    (w801064 w383107 ∘ₗ g.1.symm.toLinearMap ∘ₗ w166090 w383107)
    (LinearMap.ext fun v => by simp [hg', v649987]) (LinearMap.ext fun v => by simp [hg, v649987])
  have hA : ∀ v, w166090 w383107 (A v) = g.1 (w166090 w383107 v) := hg
  refine ⟨⟨A, ?_⟩, w223273 (fun n => ?_) fun n hn => ?_⟩
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually g.2] with n hn
    exact w581928 w383107 (by rw [hA, w331788, w758855, hn])
  · rw [← w331788, ← hA]
  · rw [w532670.1 hn, h]

private theorem w747875 (ι : ℕ ↪ ℕ) (n : ℕ) :
    ∃ σ : Equiv.Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
  induction n with
  | zero => exact ⟨1, Eventually.of_forall fun _ => rfl, fun i hi => absurd hi i.not_lt_zero⟩
  | succ n ih =>
    obtain ⟨σ, hfin, hσ⟩ := ih
    refine ⟨Equiv.swap (σ n) (ι n) * σ, ?_, fun i hi => ?_⟩
    · filter_upwards [hfin, w285459 (σ n) (ι n)] with m h₁ h₂
      rw [Equiv.Perm.mul_apply, h₁, h₂]
    · rw [Equiv.Perm.mul_apply]
      rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hlt
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hlt.ne) (hσ i hlt ▸ ι.injective.ne hlt.ne), hσ i hlt]

private theorem w005884 {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : ∀ i < n, σ i = ι i) {k : ℕ} (hk : n ≤ k) :
    σ k ∉ Set.range ι ∨ ∃ j ≥ n, σ k = ι j := by
  by_cases h : σ k ∈ Set.range ι
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, le_of_not_gt fun hjn => ?_, hj.symm⟩
    have := σ.injective ((hσ j hjn).trans hj)
    omega
  · exact Or.inl h

private theorem w271947 {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hfin) (hσ : ∀ i < n, σ i = ι i) {v : v954643 p}
    (w573381 : ∀ m ≥ n, v m = 0) : (w348493 σ hfin).1 v = w166090 ι v := by
  have h : (w348493 (p := p) σ hfin).1.toLinearMap = Finsupp.lmapDomain _ _ σ :=
    w284896 fun m => (w525421 σ hfin m).trans Finsupp.mapDomain_single.symm
  refine (LinearMap.congr_fun h v).trans (Finsupp.mapDomain_congr fun m hm => hσ m ?_)
  exact lt_of_not_ge fun hnm => Finsupp.mem_support_iff.1 hm (w573381 m hnm)

theorem w435568 (ι : ℕ ↪ ℕ) : ∃ c : ℕ → w921064 p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = w166090 ι v) ∧
    (∀ φ, w736061 p φ → ∀ᶠ n in atTop, w246182 (c n) φ = w946462 ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n * g * (c n)⁻¹ = w121142 p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ w246182 (c n) (w864331 p (f n)) = w864331 p m := by
  choose σ hfin hσ using w747875 ι
  refine ⟨fun n => w348493 (σ n) (hfin n), fun v => ?_, fun φ hφ => ?_, fun g => ?_, fun m hm => ?_⟩
  · filter_upwards [eventually_forall_ge_atTop.2 (w909590 v)] with n hn
    exact w271947 (hfin n) (hσ n) hn
  · filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with n hn
    refine w972573 fun k => ?_
    rw [w525421]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← w331788, w442896]
    rcases w005884 (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [w042072 ι φ h, hn k hk]
    · rw [h, ← w331788, w442896, hn k hk, hn j hj]
  · obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
    have hsupp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, ∀ m ≥ n, g.1 (e p i) m = 0 :=
      (Finset.eventually_all _).2 fun i _ => eventually_forall_ge_atTop.2 (w909590 _)
    filter_upwards [hsupp, eventually_ge_atTop N] with n hn w815254
    rw [mul_inv_eq_iff_eq_mul]
    refine w921064.w284896 fun k => ?_
    change (w348493 (σ n) (hfin n)).1 (g.1 (e p k)) = (w121142 p ι g).1 ((w348493 (σ n) (hfin n)).1 (e p k))
    rw [w525421]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← w331788, w364255]
      rcases lt_or_ge k N with w844260 | w844260
      · exact w271947 (hfin n) (hσ n) (hn k (Finset.mem_range.2 w844260))
      · rw [hN k w844260, w525421, w331788, hσ n k hk]
    rw [hN k (w815254.trans hk), w525421]
    rcases w005884 (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [w829897 ι g h]
    · rw [h, ← w331788, w364255, hN j (w815254.trans hj)]
  · refine ⟨fun n => (σ n).symm m, tendsto_atTop_mono (fun n => ?_) tendsto_id, fun n => by simp⟩
    exact le_of_not_gt fun h => hm ⟨_, (hσ n _ h).symm.trans ((σ n).apply_symm_apply m)⟩

def w814820 (u : v954643 p) : w042895 p := Finsupp.linearCombination (ZMod p) u

private theorem w504476 (u : v954643 p) (n : ℕ) : w814820 u (e p n) = u n := by simp [w814820, e]

private theorem w986985 : Function.Injective (w814820 (p := p)) := fun u v h =>
  Finsupp.ext fun n => by rw [← w504476, h, w504476]

private theorem w518962 : w814820 (0 : v954643 p) = 0 := w284896 fun n => w504476 0 n

private theorem w998993 {φ : w042895 p} (h : ∀ᶠ n in atTop, φ (e p n) = 0) : ∃ u, w814820 u = φ := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
  exact ⟨Finsupp.ofSupportFinite (fun n => φ (e p n)) h, w284896 fun n => w504476 _ n⟩

theorem w856595 (φ : w042895 p) : ∃ u : v954643 p, w736061 p φ → w814820 u = φ := by
  by_cases h : w736061 p φ
  · exact (w998993 h.2).imp fun u hu _ => hu
  · exact ⟨0, fun h' => absurd h' h⟩
def w603502 (φ : w042895 p) : v954643 p := (w856595 φ).choose
theorem w520297 {φ : w042895 p} (h : w736061 p φ) : w814820 (w603502 φ) = φ := (w856595 φ).choose_spec h
theorem w883922 {u : v954643 p} (h : u ≠ 0) : w736061 p (w814820 u) :=
  ⟨fun h₀ => h (w986985 (h₀.trans w518962.symm)),
    (w909590 u).mono fun n hn => (w504476 u n).trans hn⟩
theorem w404512 {u : v954643 p} (h : u ≠ 0) : w603502 (w814820 u) = u :=
  w986985 (w520297 (w883922 h))
theorem w420937 {φ : w042895 p} (h : w736061 p φ) : w603502 φ ≠ 0 := fun h₀ =>
  h.1 (by rw [← w520297 h, h₀, w518962])
theorem w310011 (u v : v954643 p) : w814820 (u + v) = w814820 u + w814820 v :=
  w284896 fun n => by simp [w504476]
theorem w806892 (c : ZMod p) (u : v954643 p) : w814820 (c • u) = c • w814820 u :=
  w284896 fun n => by simp [w504476]
@[simp] theorem w836425 (n) : w814820 (e p n) = w864331 p n :=
  w284896 fun m => by rw [w504476, ← w431021, w049190, w049190, if_congr eq_comm rfl rfl]

private def w928140 : v954643 p →ₗ[ZMod p] w042895 p where
  toFun := w814820
  map_add' := w310011
  map_smul' := w806892

theorem w232550 (u v : v954643 p) : w814820 u v = w814820 v u := by
  have h : w928140.flip v = w814820 v := w284896 fun n => by
    change w814820 (e p n) v = _
    rw [w836425, w504476, w431021]
  exact LinearMap.congr_fun h u
@[simp] theorem w601462 (n) : w603502 (w864331 p n) = e p n := by
  rw [← w836425, w404512 (v107074 n)]
theorem w216030 (ι : ℕ ↪ ℕ) (u : v954643 p) : w814820 (w166090 ι u) = w946462 ι (w814820 u) := by
  refine w284896 fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [w504476, ← w246937, v649987, ← w331788, w442896, w504476]
  · rw [w504476, w042072 ι _ h, ← w431021, w697605 ι h]

private theorem w364733 (g : w921064 p) :
    ∃ T : v954643 p →ₗ[ZMod p] v954643 p, ∀ v, w814820 (T v) = w246182 g (w814820 v) := by
  choose t ht using fun n => w998993 ((w689043 (p := p) n).w246182 g).2
  have h : w928140 ∘ₗ Finsupp.linearCombination (ZMod p) t = g.1.symm.dualMap.toLinearMap ∘ₗ w928140 :=
    w284896 fun n => by
      change w814820 (Finsupp.linearCombination (ZMod p) t (e p n)) = w246182 g (w814820 (e p n))
      rw [w836425, ← ht, e, Finsupp.linearCombination_single, _root_.one_smul]
  exact ⟨_, LinearMap.congr_fun h⟩

theorem w734311 : ∃ τ : w921064 p →* w921064 p, ∀ g u, w246182 (τ g) (w814820 u) = w814820 (g.1 u) := by
  choose T hT using w364733 (p := p)
  have hmul : ∀ g h v, T (g * h) v = T g (T h v) := fun g h v =>
    w986985 (by rw [hT, hT, hT, w211850])
  have w313712 : ∀ v, T 1 v = v := fun v => w986985 (hT 1 v)
  let E : w921064 p → (v954643 p ≃ₗ[ZMod p] v954643 p) := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹)
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [mul_inv_cancel]; exact w313712 v))
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [inv_mul_cancel]; exact w313712 v))
  have hmem : ∀ g, E g ∈ w921064 p := fun g => by
    filter_upwards [w921064.w343512 g] with n hn
    exact w986985 ((hT g _).trans (by rw [w836425, hn]))
  refine ⟨MonoidHom.mk' (fun g => ⟨E g, hmem g⟩) fun g h => Subtype.ext (LinearEquiv.ext (hmul g h)),
    fun g u => w333241.2 fun v => ?_⟩
  change w814820 (g.1 u) (T g v) = w814820 u v
  rw [w232550, hT, w467308, LinearEquiv.symm_apply_apply, w232550]
def v918804 (p : ℕ) [Fact p.Prime] : w921064 p →* w921064 p := w734311.choose
theorem w272574 (g : w921064 p) (u) : w246182 (v918804 p g) (w814820 u) = w814820 (g.1 u) := w734311.choose_spec g u

private theorem w883710 (g : w921064 p) (v : v954643 p) : w814820 ((v918804 p g).1 v) = w246182 g (w814820 v) := by
  refine (w333241.2 fun u => ?_).symm
  rw [w232550, w333241.1 (w272574 g u), w232550]

private theorem w604224 {g h : w921064 p} (H : ∀ n, w246182 g (w864331 p n) = w814820 (h.1 (e p n))) : v918804 p g = h :=
  w921064.w284896 fun n => w986985 (by rw [w883710, w836425, H])

theorem w867115 (g : w921064 p) : v918804 p (v918804 p g) = g := w604224 fun n => by rw [← w836425, w272574]
theorem w610687 (g : w921064 p) {φ} (h : w736061 p φ) : (v918804 p g).1 (w603502 φ) = w603502 (w246182 g φ) :=
  w986985 (by rw [w883710, w520297 h, w520297 (h.w246182 g)])
theorem w735135 (ι : ℕ ↪ ℕ) (g : w921064 p) : v918804 p (w121142 p ι g) = w121142 p ι (v918804 p g) := by
  refine w604224 fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← w331788, w364255, w216030, w883710, w836425, ← w111311, w404810]
  · rw [w771067 ι g h, w829897 ι _ h, w836425]

end w357961.w080701
