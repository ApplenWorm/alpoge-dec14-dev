import P.M61545
import P.M84990
import P.M22530

set_option autoImplicit false
noncomputable section
namespace w175273.Sc
open Matrix Complex w581521 w581521.L w175273.S w175273.v071449 Set Filter Topology
open w228282 (w221971 v708981)
variable {n : ℕ} {D : w194980 n} {μ₀ μ : w295602 n ℂ} {k k' : ℕ} {χ χ' : w295602 n ℚ} {f f' : w196953 D μ₀ → ℂ} {F : w295602 n ℂ → ℂ} {b : w427199 n ℝ}
variable (D μ₀) in
def w942977 : Subalgebra ℂ (w427199 n ℝ → ℂ) where
  carrier := {φ | ∃ (C : ℝ) (N : ℕ), ∀ a, w323984 D μ₀ a → ‖φ a‖ ≤ C * v115716 a ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun a u => ((norm_mul_le _ _).trans
    (mul_le_mul (h a u) (h' a u) (norm_nonneg _) ((norm_nonneg _).trans (h a u)))).trans_eq (by ring)⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨|C| + |C'|, N + N', fun a u => by
    have k : ∀ (C : ℝ) (j : ℕ), j ≤ N + N' → C * v115716 a ^ j ≤ |C| * v115716 a ^ (N + N') := fun C j l =>
      mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (w415075 a) l) (pow_nonneg (zero_le_one.trans (w415075 a)) _) (abs_nonneg C)
    exact (norm_add_le _ _).trans ((add_le_add ((h a u).trans (k C N (by omega))) ((h' a u).trans (k C' N' (by omega)))).trans_eq
      (add_mul _ _ _).symm)⟩
  algebraMap_mem' := fun c => ⟨‖c‖, 0, fun _ _ => by simp⟩
theorem mk (h : w380327 D μ₀ k χ f) (g : ∀ μ B, w012146 D μ₀ μ B → (fun a => f (v071449.v481252 (v708981 a) B)) ∈ w942977 D μ₀) : w951978 D μ₀ k χ f :=
  ⟨h.holo, fun μ B u => h.wt B ⟨μ, u⟩, fun s v μ B u => h.index s v B ⟨μ, u⟩, g⟩
theorem v810690 (h : w951978 D μ₀ k χ f) (h' : w951978 D μ₀ k' χ' f') : w951978 D μ₀ (k + k') (χ + χ') (f * f') :=
  mk ((w326814 h).mul (w326814 h')) fun μ B u => (w942977 D μ₀).mul_mem (h.w609506 μ B u) (h'.w609506 μ B u)
theorem w084076 (z : ℂ) : w951978 D μ₀ 0 0 fun _ => z := mk (w380327.c z) fun _ _ _ => (w942977 D μ₀).algebraMap_mem z
theorem w755996 (h : w951978 D μ₀ k χ f) (h' : w951978 D μ₀ k χ f') : w951978 D μ₀ k χ (f + f') :=
  ⟨h.holo.add h'.holo, fun μ B u g v => (add_mul _ _ _).trans (congrArg₂ (· + ·) (h.wt μ B u g v) (h'.wt μ B u g v)),
    fun s v μ B u => (congrArg₂ (· + ·) (h.index s v μ B u) (h'.index s v μ B u)).trans (mul_add _ _ _).symm,
    fun μ B u => (w942977 D μ₀).add_mem (h.w609506 μ B u) (h'.w609506 μ B u)⟩
variable (D μ₀) in
def w414082 (k : ℕ) : Submodule ℂ (w196953 D μ₀ → ℂ) := Submodule.span ℂ {f | ∃ χ, w951978 D μ₀ k χ f}
theorem w343280 (h : w951978 D μ₀ k χ f) : f ∈ w414082 D μ₀ k := Submodule.subset_span ⟨χ, h⟩
theorem w212386 (T : (w196953 D μ₀ → ℂ) →ₗ[ℂ] w196953 D μ₀ → ℂ) (t : ∀ χ f, w951978 D μ₀ k χ f → T f ∈ w414082 D μ₀ k') (h : f ∈ w414082 D μ₀ k) :
    T f ∈ w414082 D μ₀ k' := (Submodule.span_le (p := (w414082 D μ₀ k').comap T)).2 (fun f u => u.elim fun χ => t χ f) h
theorem w419772 (h : f ∈ w414082 D μ₀ k) (h' : f' ∈ w414082 D μ₀ k') : f * f' ∈ w414082 D μ₀ (k + k') :=
  w212386 (LinearMap.mulRight ℂ f') (fun _ f u => w212386 (LinearMap.mulLeft ℂ f) (fun _ _ v => w343280 (v810690 u v)) h') h
theorem w323582 (h : f ∈ w414082 D μ₀ k) (q : ℕ) : f ^ q ∈ w414082 D μ₀ (k * q) := by
  induction q with
  | zero => exact w343280 (w084076 1)
  | succ q ih => rw [pow_succ]; exact w419772 ih h
theorem w214194 (h : f ∈ w414082 D μ₀ k) : ∃ (s : Finset (w295602 n ℚ)) (g : w295602 n ℚ → w196953 D μ₀ → ℂ),
    (∀ χ ∈ s, w951978 D μ₀ k χ (g χ)) ∧ f = ∑ χ ∈ s, g χ := by
  classical
  induction h using Submodule.span_induction with
  | mem F h => exact h.elim fun χ' u => ⟨{χ'}, fun _ => F, by simpa using u, by simp⟩
  | zero => exact ⟨∅, 0, by simp, by simp⟩
  | smul z F _ h =>
    obtain ⟨s, f, p, rfl⟩ := h
    exact ⟨s, fun χ => z • f χ, fun χ u => by
      have := v810690 (w084076 z) (p χ u)
      rw [zero_add, zero_add] at this
      exact this, Finset.smul_sum⟩
  | add F F' _ _ h h' =>
    obtain ⟨s, f, p, rfl⟩ := h
    obtain ⟨s', f', p', rfl⟩ := h'
    refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by
      simp [Finset.sum_add_distrib]⟩
    by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
    exacts [w755996 (p χ v) (p' χ v'), p χ v, p' χ v', ((Finset.mem_union.1 u).elim v v').elim]
variable (D μ₀) in
def w492462 : Subalgebra ℂ (w295602 n ℂ → ℂ) where
  carrier := {F | ∃ f ∈ w414082 D μ₀ 0, ∀ μ B, w012146 D μ₀ μ B → f B = F μ}
  mul_mem' := fun ⟨_, a, h⟩ ⟨_, a', h'⟩ => ⟨_, (w419772 a a' :), fun μ B u => congrArg₂ (· * ·) (h μ B u) (h' μ B u)⟩
  add_mem' := fun ⟨_, a, h⟩ ⟨_, a', h'⟩ => ⟨_, add_mem a a', fun μ B u => congrArg₂ (· + ·) (h μ B u) (h' μ B u)⟩
  algebraMap_mem' := fun c => ⟨_, w343280 (w084076 c), fun _ _ _ => rfl⟩
theorem w914461 (h : w951978 D μ₀ k χ f) : w951978 D.v906890 μ₀ k χ f := ⟨h.1, h.2, h.3, h.4⟩
theorem w348822 (h : F ∈ w492462 D μ₀) : F ∈ w414667 D.v906890 μ₀ := by
  obtain ⟨f, a, h⟩ := h
  obtain ⟨s, g, p, rfl⟩ := w214194 a
  exact ⟨0, s, g, fun χ o => ⟨w914461 (p χ o), fun _ _ x v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, fun μ B u => Eq.congr_left ((h μ B u).symm.trans (Finset.sum_apply _ _ _))⟩
theorem w667706 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ν : E → w295602 n ℂ} {L : E → w196953 D μ₀} {v : E} (h : F ∈ w492462 D μ₀)
    (a : AnalyticAt ℂ L v) (e : ∀ᶠ w in 𝓝 v, w012146 D μ₀ (ν w) (L w)) : AnalyticAt ℂ (fun w => F (ν w)) v := by
  obtain ⟨f, m, h⟩ := h
  obtain ⟨s, g, p, rfl⟩ := w214194 m
  refine AnalyticAt.congr (f := fun w => ∑ χ ∈ s, g χ (L w)) (Finset.analyticAt_fun_sum s fun χ t => analyticWithinAt_univ.1 ?_)
    (e.mono fun w t => (Finset.sum_apply _ _ _).symm.trans (h _ _ t))
  exact (((p χ t).holo _ ⟨_, e.self_of_nhds⟩).comp (s := {w | w012146 D μ₀ (ν w) (L w)}) a.analyticWithinAt
    fun w t => ⟨_, t⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds e)
variable (c : w632472 D μ₀)
include c
theorem w257821 (h : f ∈ w414082 D μ₀ 0) : ∃ F ∈ w492462 D μ₀, ∀ μ B, w012146 D μ₀ μ B → f B = F μ := by
  choose! B₁ h₁ using c.ex
  have k : ∀ μ B, w012146 D μ₀ μ B → f B = f (B₁ μ) := fun μ B u => by
    obtain ⟨s, g, p, rfl⟩ := w214194 h
    obtain ⟨t, d, rfl⟩ := c.two μ _ _ (h₁ μ u.1) u
    rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun χ v => (mul_one _).symm.trans ((p χ v).wt μ _ (h₁ μ u.1) t d)
  exact ⟨_, ⟨f, h, k⟩, k⟩
theorem w239684 (u : w323984 D μ₀ b) (h : w951978 D μ₀ k χ f) : w951978 D μ₀ k χ (f ∘ v071449.v481252 (v708981 b)) :=
  mk ⟨(w326814 h).holo.comp (fun B _ => (w439844 _ B).analyticWithinAt) fun _ => w478022 u,
    fun B m g d => (congrArg (f · * _) (w814182 _)).trans ((w326814 h).wt _ (w478022 u m) g d), fun s v B m =>
      (congrArg f (by rw [v071449.w873907, v071449.w873907, w694766 u v])).trans ((w326814 h).index s v _ (w478022 u m))⟩ fun μ B m => by
    obtain ⟨C, N, g⟩ := h.w609506 μ B m
    refine ⟨|C| * v115716 b ^ N, N, fun a w => ?_⟩
    show ‖f (v071449.v481252 (v708981 b) (v071449.v481252 (v708981 a) B))‖ ≤ _
    rw [v071449.w873907, ← w024719, mul_assoc, ← mul_pow, mul_comm (v115716 b)]
    have p := zero_le_one.trans (w415075 (a * b))
    exact (g _ (c.grp a b w u).1).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ p (w977174 a b) N) (pow_nonneg p N) (abs_nonneg C))
theorem w420815 {Γ : Subgroup (w473129 n)} (A : v724242 D μ₀ Γ) {γ} (u : γ ∈ Γ) (h : F ∈ w492462 D μ₀) :
    (fun μ => F (w656176 ℂ γ *ᵥ μ)) ∈ w492462 D μ₀ := by
  obtain ⟨f, m, h⟩ := h
  have a : w323984 D μ₀ (w656176 ℝ γ⁻¹) := A.1 _ (inv_mem u)
  refine ⟨_, w212386 (LinearMap.funLeft ℂ ℂ (v071449.v481252 (v708981 (w656176 ℝ γ⁻¹)))) (fun _ _ v => w343280 (w239684 c a v)) m, fun μ B v => h (w656176 ℂ γ *ᵥ μ)
    (v071449.v481252 (v708981 (w656176 ℝ γ⁻¹)) B) (w281198 (w302944 a.2.1) (w985350 a) (w431701 γ ▸ w748455 (A.1 γ u) v.1) ?_)⟩
  rwa [w431701, mulVec_mulVec, (w619373 (R := ℂ) γ).2, one_mulVec]
variable {σ : MvPolynomial (Fin n × Fin (w293545 D μ₀)) ℂ} {q : ℕ}
omit c in
def w165243 (σ : MvPolynomial (Fin n × Fin (w293545 D μ₀)) ℂ) (B : w196953 D μ₀) : ℂ := MvPolynomial.eval (fun p => B p.1 p.2) σ
theorem w221760 (d : ∀ μ B, w012146 D μ₀ μ B → w165243 σ B ≠ 0) {s} (u : s ∈ G D ℂ 2) {B} (m : w012146 D μ₀ μ B) :
    w165243 σ (v071449.v481252 (v885041 D s) B) = w165243 σ B := by
  obtain ⟨p, e⟩ : ∃ p : Polynomial ℂ, ∀ t, p.eval t = w165243 σ (v071449.v481252 (v885041 D (t • s)) B) :=
    ⟨σ.eval₂ Polynomial.C fun i => .C (B i.1 i.2) + .X * .C (v071449.v481252 (ad D.L ℂ s) B i.1 i.2), fun t => by
      rw [MvPolynomial.polynomial_eval_eval₂, show (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ from
        RingHom.ext fun _ => Polynomial.eval_C]
      refine congrArg (fun x => MvPolynomial.eval x σ) (funext fun i => ?_)
      simp [v071449.v481252, v885041, w758509, transpose_add, Matrix.add_mul, mul_comm t]⟩
  have := Polynomial.eq_C_of_degree_le_zero (p := p) (not_lt.1 fun l => (exists_root l).elim fun t r =>
    d _ _ (c.w665059 ((G D ℂ 2).smul_mem t u) m) ((e t).symm.trans r))
  have e1 := e 1
  have e0 := e 0
  rw [this, Polynomial.eval_C] at e1 e0
  rw [one_smul] at e1
  rw [← e1, e0, zero_smul, w603365, v071449.w129485]
theorem w562134 (d1 : ∀ B g, w165243 σ (w894435 B g) = g.det ^ q * w165243 σ B) (d : ∀ μ B, w012146 D μ₀ μ B → w165243 σ B ≠ 0) (h : f ∈ w414082 D μ₀ k) :
    f ^ q * w165243 σ ^ k ∈ w414082 D μ₀ 0 := by
  refine w212386 (LinearMap.mulRight ℂ (w165243 σ ^ k)) (fun χ f h => w343280 (χ := χ) (mk ⟨h.holo.mul fun B _ => (AnalyticAt.pow ?_ k).analyticWithinAt,
    fun B m g z => ?_, fun s v B ⟨μ, m⟩ => ?_⟩ fun μ B m => (w942977 D μ₀).mul_mem (h.w609506 μ B m) (pow_mem (w047497 (R := w942977 D μ₀)
      (a := fun a (p : Fin n × Fin (w293545 D μ₀)) => v071449.v481252 (v708981 a) B p.1 p.2) (fun i => ?_) σ) k))) (w323582 h q)
  · exact AnalyticAt.comp (g := fun x => MvPolynomial.eval x σ) (f := fun (B : w196953 D μ₀) p => B p.1 p.2)
      (AnalyticOnNhd.eval_mvPolynomial σ _ (mem_univ _)) (AnalyticAt.pi fun i => w341602 B i.1 i.2)
  · show f _ * w165243 σ _ ^ k * _ = f B * w165243 σ B ^ k
    rw [d1, ← (w326814 h).wt B m g z]; ring
  · show f _ * w165243 σ _ ^ k = _ * (f B * w165243 σ B ^ k)
    rw [w221760 c d v m, (w326814 h).index s v B ⟨μ, m⟩, mul_assoc]
  · have : (fun a : w427199 n ℝ => v071449.v481252 (v708981 a) B i.1 i.2) = ∑ j, fun a : w427199 n ℝ => (a j i.1 : ℂ) * B j i.2 := funext fun a => by
      rw [Finset.sum_apply]; rfl
    refine this ▸ sum_mem fun j _ => (w942977 D μ₀).mul_mem (x := fun a => (a j i.1 : ℂ)) (y := algebraMap ℂ _ (B j i.2))
      ⟨1, 1, fun a _ => ?_⟩ ((w942977 D μ₀).algebraMap_mem _)
    simpa using w678616 a j i.1
open v805736.w446365 (w844588)
variable {Γ Λ : Subgroup (w473129 n)} {A W : Set (w295602 n ℂ)}
omit c in
theorem w462744 (a : v724242 D μ₀ Γ) (h : w032288 D W) : w032288 D (w557745 Γ W) := fun s u _ ⟨γ, v, p, w, e⟩ => ⟨γ, v, _, h s u p w, by
  rw [e, mulVec_mulVec, mulVec_mulVec, ← w431701]
  exact congrArg (· *ᵥ p) (w694766 (a.1 γ v) (w262235 u)).symm⟩
omit c in
theorem w784546 (m : μ ∈ v202846 D μ₀) {s} (u : s ∈ G D ℂ 2) : (1 + ad D.L ℂ s) *ᵥ μ = μ + s := by
  obtain ⟨J, v, t, a, b, c, (rfl : μ = w539019 D J v t)⟩ := connectedComponentIn_subset _ _ m
  rw [w609786 c u, w950353 a b c, w950353 a b (add_mem u c)]
  abel
theorem v034202 (d1 : ∀ B g, w165243 σ (w894435 B g) = g.det ^ q * w165243 σ B)
    (d : ∀ μ B, w012146 D μ₀ μ B → w165243 σ B ≠ 0) {s : Finset (w295602 n ℚ)} {f : w295602 n ℚ → w196953 D μ₀ → ℂ} (h : ∀ χ ∈ s, w232148 D μ₀ Γ k χ (f χ)) :
    ∃ ψ ∈ w492462 D μ₀, ∀ μ B, w012146 D μ₀ μ B → ψ μ = (∑ χ ∈ s, f χ B) ^ q * w165243 σ B ^ k :=
  (w257821 c (w562134 c d1 d (sum_mem fun χ u => w343280 (w949758 (h χ u))))).imp fun _ u =>
    ⟨u.1, fun μ B v => by rw [← u.2 μ B v, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, Finset.sum_apply]⟩
theorem gen (w341874 : w447751) (w603763 : w594480) (h₀ : μ₀ ∈ w715738 D) {G : v783488.w207321} {ν : v783488.w541248 G → w295602 n ℂ} (k : w642604 D μ₀ Γ A (w492462 D μ₀) ν) (w109143 : w781405)
    (q0 : 0 < q) (d1 : ∀ B g, w165243 σ (w894435 B g) = g.det ^ q * w165243 σ B)
    (d : ∀ μ B, w012146 D μ₀ μ B → w165243 σ B ≠ 0) (ne : A.Nonempty) (us : w032288 D A) (a : v724242 D μ₀ Λ) :
    w810138.F.w989219 (v202846 D μ₀) (w382262 D μ₀ Λ) (w228282.v954721 (Eqv D Λ) A) := by
  obtain ⟨Λ', le, a', -⟩ := (w109143 n D μ₀ h₀).2.2 Λ Γ a k.ar
  have w130284 := up (fun _ u _ => w420815 c a u) a a' (le.trans inf_le_left) 
    (v105279 (fun _ u _ => w420815 c k.ar u) w341874 w603763 h₀ k a' (le.trans inf_le_right))
  have z : ∀ Y, w810138.F.v556251 (v202846 D μ₀) (w382262 D μ₀ Λ) Y → ¬ w228282.v954721 (Eqv D Λ) A ⊆ Y →
      ∃ ψ ∈ w492462 D μ₀, (∃ v ∈ G.X, ψ (ν v) ≠ 0) ∧ ∀ p ∈ Y, ψ p = 0 := fun Y y u => by
    obtain ⟨_, ⟨p, w, r⟩, u⟩ := not_subset.1 u
    obtain ⟨F, ⟨j, s, f, f1, w085608⟩, f2, w207706⟩ := (w844588.1 y).2 p (k.im.2.2 w) fun i => u ((c.v954721 a y).le ⟨p, i, r⟩)
    obtain ⟨ψ, p1, p2⟩ := v034202 c d1 d fun χ i => (f1 χ i).1
    replace p2 : ∀ μ ∈ v202846 D μ₀, ψ μ = 0 ↔ F μ = 0 := fun μ m => by
      obtain ⟨B, b⟩ := c.ex μ m
      simp [p2 μ B b, w085608 μ B b, d μ B b, q0.ne']
    obtain ⟨v, i, rfl⟩ := k.im.2.1.ge w
    exact ⟨ψ, p1, ⟨v, i, mt (p2 _ (k.im.2.2 w)).1 f2⟩, fun p i => (p2 p ((w844588.1 y).1 i)).2 (w207706 p i)⟩
  rw [v500819 us] at z ⊢
  refine ⟨(c.w465068 a _).2 ⟨((w603763 n D.v906890 μ₀ h₀ Λ a).1 _).2 ⟨w844588.2 ⟨fun _ ⟨γ, u, p, w, e⟩ => e ▸ w176342 a u (k.im.2.2 w), fun q m y =>
    (w130284 q m y).imp fun F u => ⟨w348822 u.1, u.2⟩⟩, (v500819 w365696).trans w349744⟩, (v500819 (w462744 a us)).trans w349744⟩, ne.mono w919389,
      fun Y Z y y' u => by_contra fun t => ?_⟩
  obtain ⟨ψ, p1, p2, w042049⟩ := z Y y fun i => t (.inl i)
  obtain ⟨ψ', p1', p2', w171658⟩ := z Z y' fun i => t (.inr i)
  obtain ⟨v, i, j⟩ := v224196 G.op k.im.1.isPreconnected (k.w464246 ψ p1) (k.w464246 ψ' p1') p2 p2'
  exact j (mul_eq_zero.2 ((u (w919389 (k.im.2.1.le ⟨v, i, rfl⟩))).imp (w042049 _) (w171658 _)))
end w175273.Sc
