import P.M56581
import P.M67570
import P.M46721
import P.M27638
import P.M71544
import P.M11062
import P.M11057

set_option autoImplicit false
noncomputable section
namespace w399838.C.w872037
open Matrix Finset Filter Topology w581521 w581521.w704916 w581521.w704916.P
open w240050 (w151962)
open w933418 (v083616)
open w397618 (w340002 w534253 w057085 Is)
open w964983.P (w902096)
variable {D : w063846} {K : w151962 D} {μ : w018474 K} {T : w534253} {o : w057085 T D} {m : T.w558391} {ψ : T.F →+* μ.M} {f f' : w295602 D.n ℝ → ℂ} {a a' : μ.M}
  {F G : T.R} {j : ℕ}
local notation "w243174" => algebraMap ℂ (w018474.M μ)

variable (μ) in
def w925012 (f : w295602 D.n ℝ → ℂ) (a : μ.M) : Prop := ∀ y ∈ D.X, w820043 μ y a (f y)
variable (μ) in
theorem w925012.ex (h : f ∈ D.w414667) : ∃ a, w925012 μ f a :=
  (μ.w972899 f h 1 (w902096 D).one_mem).imp fun _ q y hy => ⟨(q y hy one_ne_zero).1, (mul_one _).symm.trans (q y hy one_ne_zero).2⟩
theorem w925012.eq (h : w925012 μ f a) (h' : w925012 μ f' a') (e : ∀ y ∈ D.X, f y = f' y) : a = a' :=
  w847823 fun y hy _ => by rw [(h y hy).2, e y hy]; exact h' y hy
theorem w925012.mul (h : w925012 μ f a) (h' : w925012 μ f' a') : w925012 μ (fun y => f y * f' y) (a * a') := fun y hy => (h y hy).mul hy (h' y hy)
theorem w925012.pow (h : w925012 μ f a) (n : ℕ) : w925012 μ (fun y => f y ^ n) (a ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact fun y hy => w820043.v122109 hy
  | succ n ih => simp only [pow_succ]; exact ih.mul h
theorem w925012.const (z : ℂ) : w925012 μ (fun _ => z) (w243174 z) := fun _ hy => w820043.const hy z
theorem w925012.w107538 (h : w925012 μ f a) (p : Fin K.N) :
    w925012 μ (fun y => fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (Pi.single p 1)) (μ.ξ (K.Bᵀ p) a) := fun y hy =>
  ⟨w320728 hy (h y hy).1 _, by
    show _ = fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (Pi.single p 1)
    rw [Filter.EventuallyEq.fderiv_eq (f := fun u => μ.val (K.pt u) a) (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ hy).1)
      fun u p => (h _ (K.bij.1 u p).1).2.symm), ((μ.hom _ hy).2.2.2 _ (h _ hy).1).2.2.2.2.2]
    exact congrArg (fun z => μ.val y (μ.ξ z a)) (mulVec_single_one K.B p).symm⟩
def w850611 (Z : Fin (K.N + 1) → μ.M) : μ.M :=
  (of fun i => Fin.cons (Z i) fun p => μ.ξ (K.Bᵀ p) (Z i) : Matrix (Fin (K.N + 1)) (Fin (K.N + 1)) μ.M).det
theorem w925012.v778588 {Θ : Fin (K.N + 1) → w295602 D.n ℝ → ℂ} {Z : Fin (K.N + 1) → μ.M} (h : ∀ i, w925012 μ (Θ i) (Z i)) :
    w925012 μ (w234091.v778588 K.tow122178 Θ) (w850611 Z) := fun y hy => by
  unfold w850611 w234091.v778588
  refine w445168.det hy fun i j => ?_
  refine Fin.cases ?_ (fun p => ?_) j
  exacts [h i y hy, (h i).w107538 p y hy]
theorem w925012.w318516 (h : w925012 μ (w320023 o F) a) (h' : w925012 μ (w320023 o G) a') : w925012 μ (w320023 o (F * G)) (a * a') := fun y hy => by
  rw [w049218]; exact h.mul h' y hy
theorem w925012.w252397 (h : w925012 μ (w320023 o F) a) (n : ℕ) : w925012 μ (w320023 o (F ^ n)) (a ^ n) := fun y hy => by
  rw [w320023, map_pow]; exact h.pow n y hy
theorem w524589 (h : T.v593690 j F) (n : ℕ) : T.v593690 (n * j) (F ^ n) := fun s x => by
  have := h s x
  simp only at this ⊢
  rw [map_pow, map_pow, this, mul_pow, pow_mul']

variable (μ) in
def w463224 : Subring μ.M where
  carrier := {a | ∃ f ∈ D.w414667, w925012 μ f a}
  mul_mem' := fun ⟨_, p, q⟩ ⟨_, r, s⟩ => ⟨_, (w902096 D).mul_mem p r, q.mul s⟩
  one_mem' := ⟨_, (w902096 D).one_mem, fun _ hy => w820043.v122109 hy⟩
  add_mem' := fun ⟨_, p, q⟩ ⟨_, r, s⟩ => ⟨_, (w902096 D).add_mem p r, fun y hy => (q y hy).add hy (s y hy)⟩
  zero_mem' := ⟨_, (w902096 D).zero_mem, fun _ hy => w820043.v665726 hy⟩
  neg_mem' := fun ⟨_, p, q⟩ => ⟨_, (w902096 D).neg_mem p, fun y hy => (q y hy).v480196 hy⟩
theorem w300208 (z : ℂ) : w243174 z ∈ w463224 μ := ⟨_, (w902096 D).algebraMap_mem z, w925012.const z⟩
theorem w040622 (w457948 : v783488.v824674) (p : Fin K.N) (a : μ.M) (h : a ∈ w463224 μ) : μ.ξ (K.Bᵀ p) a ∈ w463224 μ := by
  obtain ⟨𝓗, h1, h2, -⟩ := w457948 D K.tow122178
  obtain ⟨f, hf, l⟩ := h
  exact ⟨_, (h1 _).1 (h2 (fun v => f (K.pt v)) ((h1 _).2 (v783488.w505966.w887782 hf fun y hy =>
    congrArg f (K.bij.2 y hy).2.1)) (Pi.single p 1)), l.w107538 p⟩
theorem w691823 (w457948 : v783488.v824674) (x : w295602 D.n ℂ) (a : μ.M) (h : a ∈ w463224 μ) : μ.ξ x a ∈ w463224 μ := by
  obtain ⟨𝓗, h1, -, h3, -⟩ := w457948 D K.tow122178
  have v : ∀ p, μ.v p ∈ w463224 μ := fun p => ⟨_, (h1 _).1 (h3 p), fun y hy => (μ.hom y hy).2.1 p⟩
  have Z : ∀ i j, ad D.L μ.M (K.B.map w243174 *ᵥ μ.v) i j ∈ w463224 μ :=
    w683787 D.L.c (w430380 (A := K.B.map w243174) (fun k p => w300208 (K.B k p)) v)
  have two := w300208 (μ := μ) 2⁻¹
  rw [map_inv₀, map_ofNat] at two
  rw [μ.ch]
  refine sum_mem fun p _ => mul_mem ?_ (w040622 w457948 p a h)
  rw [congrFun (μ.w139685 x) p]
  exact w430380 (A := K.A.map w243174) (fun p i => w300208 (K.A p i)) (w430380 (x := w243174 ∘ x) (w444512 Z two) fun k => w300208 (x k)) p
theorem w699435 (w457948 : v783488.v824674) {Z : Fin (K.N + 1) → μ.M} (h : ∀ i, Z i ∈ w463224 μ) : w850611 Z ∈ w463224 μ := by
  unfold w850611
  refine (w353565.det (e := 0) fun i j => .v376620 ?_).v651521
  refine Fin.cases ?_ (fun p => ?_) j
  exacts [h i, w040622 w457948 p _ (h i)]
theorem w359703 (c : w704916.v405338 μ K.N) : (of fun b p => c.δ b (μ.v p)) * (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)) = 1 :=
  Matrix.ext fun b j => (c.sp b (c.t j)).symm.trans ((c.dt b j).trans Matrix.one_apply.symm)
theorem w513848 (g : T.G) (hF : T.v593690 j F) {y : w295602 D.n ℝ} (hy : y ∈ D.X) :
    w320023 o (T.ρ g⁻¹ F) y * D.w825404 (v083616 (o.mat g)) y ^ (T.k * j) = w320023 o F (w343542 (o.mat g) *ᵥ y) := by
  obtain ⟨s, hs, e⟩ := (o.sc y hy).2 g
  have e1 := T.w231077 g⁻¹ F (g • o.sec y)
  rw [inv_smul_smul] at e1
  rw [pow_mul, ← e, w320023, e1, mul_comm]
  exact (hF s _).symm.trans (congrArg (T.ev · F) hs.symm)

variable (w265582 : w758121 μ o m ψ)
include w265582
theorem w348245 {u : T.F} (hF : T.v593690 j F) (hG : T.v593690 j G) (e : T.φ u * T.ι G = T.ι F) (h : w925012 μ (w320023 o F) a)
    (h' : w925012 μ (w320023 o G) a') : ψ u * a' = a := by
  by_cases z : G = 0
  · have z' : F = 0 := w644635 (by rw [← e, z, map_zero, mul_zero])
    have k : w925012 μ (fun _ => 0) 0 := fun _ hy => w820043.v665726 hy
    rw [h.eq k fun y _ => by rw [z', w320023, map_zero], h'.eq k fun y _ => by rw [z, w320023, map_zero], mul_zero]
  obtain ⟨y, hy, n⟩ := w608167 (o := o) hG z
  have fb : ∀ F : T.R, F ∈ T.v062926 ⊥ := fun F g k => by rw [Subgroup.mem_bot.1 k, map_one]; rfl
  refine w644857 hy (((w977206 μ hG hy n).and self_mem_nhdsWithin).mono fun x ⟨p, q⟩ => ⟨_, ?_, h x q⟩)
  have v := (w265582.val (o.sec x) u (w320023 o F x / w320023 o G x)).1 ⟨j, F, fb F, G, fb G, hF, hG, p, e, div_mul_cancel₀ _ p⟩
  rw [(o.sc x q).1] at v
  have := w820043.mul q v (h' x q)
  rwa [div_mul_cancel₀ _ p] at this
theorem lam (h : K.N = T.n) : ∃ l : μ.M, ∀ (z : Fin (T.n + 1) → T.R) (J : T.R) (t : Fin T.n → T.F) (Z : Fin (K.N + 1) → μ.M) (w119405 : μ.M),
    (∀ i, T.v593690 1 (z i)) → z 0 ≠ 0 → T.v593690 (T.k * (T.n + 1) + 1) J → (∀ b, T.φ (t b) = T.ι (z b.succ) / T.ι (z 0)) →
    T.ι J = T.ι (z 0) ^ (T.k * (T.n + 1)) * T.w907786 t → (∀ i, w925012 μ (w320023 o (z (i.cast (congrArg (· + 1) h)))) (Z i)) →
    w925012 μ (w320023 o J) w119405 → w119405 = l * w850611 Z ^ T.k := by
  obtain ⟨a₀, -⟩ := ((w633122 T).2.2 m K.N).1 h (o.sec D.y₀)
  have c1 := (((w633122 T).2.2 m _).2 a₀).1
  obtain ⟨c, hc, -⟩ := w265582.co _ a₀
  obtain ⟨ν, hν⟩ := w925012.ex μ (w933127 o (j := 1) T.w450665.2)
  have w579066 := (isUnit_det_of_left_inverse (w359703 c)).ne_zero
  refine ⟨ν * ψ (T.h * (of fun a j : Fin K.N => T.d (a.cast h) (a₀.t j)).det ^ T.k) /
    (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det ^ T.k, fun z J t Z w119405 w617143 z0 w903079 ht hj w512847 w513829 => ?_⟩
  have e1 : (of fun a b => T.d a (t b)).det = (of fun a j : Fin K.N => T.d (a.cast h) (a₀.t j)).det *
      (of fun j b : Fin K.N => a₀.d j (t (b.cast h))).det := by
    rw [← det_mul, ← det_submatrix_equiv_self (finCongr h) (of fun a b => T.d a (t b))]
    exact congrArg det (Matrix.ext fun a b => c1 _ _)
  have e2 : (of fun p b : Fin K.N => μ.ξ (K.Bᵀ p) (ψ (t (b.cast h)))).det = (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det *
      ψ (of fun j b : Fin K.N => a₀.d j (t (b.cast h))).det := by
    rw [RingHom.map_det, ← det_mul]
    exact congrArg det (Matrix.ext fun p b => (w736679.v054026 ψ c1 _ _).trans (sum_congr rfl fun j _ => by rw [(hc j).1]; rfl))
  have w846178 : ∀ b : Fin K.N, Z b.succ = ψ (t (b.cast h)) * Z 0 := fun b => (w348245 w265582 (w617143 (b.cast h).succ) (w617143 0)
    (by rw [ht, div_mul_cancel₀ _ ((map_ne_zero_iff _ w644635).2 z0)]) (w512847 b.succ) (w512847 0)).symm
  have d := w524589 (w617143 0) (T.k * (T.n + 1))
  rw [mul_one] at d
  have w694113 := w348245 w265582 (u := T.h * (of fun a b => T.d a (t b)).det ^ T.k) w903079 (w606058 d (j' := 1) T.w450665.2)
    (by rw [hj, w534253.w907786, map_mul T.ι, map_pow T.ι]; ring) w513829 ((w925012.w252397 (F := z 0) (w512847 0) _).w318516 hν)
  have hp : Z 0 ^ (T.k * (T.n + 1)) = (Z 0 ^ (K.N + 1)) ^ T.k := by rw [← h, pow_mul']
  rw [← w694113, w850611, w307282 (fun p => μ.ξ (K.Bᵀ p)) Z _ w846178, e1, e2, hp, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ w579066)]
  simp only [map_mul, map_pow, mul_pow]
  ring
omit w265582

theorem w125599 (hc : Lie.w725101) (ce : Lie.w264051) (cn : w964983.w731612) (w457948 : v783488.v824674) (el : w240050.w159209) (w470490 : w156622) (ln : w510712) : w367078 := by
  intro T D o C m hm K h
  obtain ⟨μ⟩ := w470490 D K
  obtain ⟨ψ, w265582⟩ := ln T D o C m hm K μ
  obtain ⟨l, hl⟩ := lam w265582 h
  obtain ⟨c, w766565, r⟩ := w455979 fun _ : Unit => l
  have main : ∀ I, ∀ y ∈ D.X, w320023 o (m.J I) y =
      μ.val c l * w234091.v778588 K.tow122178 (fun i => w320023 o (m.z (I (i.cast (congrArg (· + 1) h))))) y ^ T.k := fun I y hy => by
    choose t ht using fun b : Fin T.n => (T.w101846 _).2 ⟨1, _, _, m.w617143 (I b.succ), m.w617143 (I 0), rfl⟩
    have e := m.jac I t ht
    have w903079 := v169275.P.w689833 (m := m) I
    by_cases z0 : m.z (I 0) = 0
    · have w085608 : w320023 o (m.z (I ((0 : Fin (K.N + 1)).cast (congrArg (· + 1) h)))) = fun _ => 0 :=
        funext fun _ => (congrArg (T.ev _) z0).trans (map_zero _)
      have w271445 : m.J I = 0 := w644635 (by
        rw [e, z0, map_zero, zero_pow (Nat.mul_pos T.kpos T.n.succ_pos).ne', zero_mul])
      have w579066 : w234091.v778588 K.tow122178 (fun i => w320023 o (m.z (I (i.cast (congrArg (· + 1) h))))) y = 0 :=
        det_eq_zero_of_row_eq_zero 0 fun j => by
          refine Fin.cases (congrFun w085608 y) (fun p => ?_) j
          show fderiv ℂ (fun v => w320023 o (m.z (I ((0 : Fin (K.N + 1)).cast (congrArg (· + 1) h)))) (K.pt v)) _ _ = 0
          rw [w085608]; simp
      rw [w271445, w579066, zero_pow T.kpos.ne', mul_zero, w320023, map_zero]
    have w715738 : ∀ g, w240050.w872068 D g → w320023 o (m.J I) (w343542 g *ᵥ c) =
        μ.val c l * w234091.v778588 K.tow122178 (fun i => w320023 o (m.z (I (i.cast (congrArg (· + 1) h))))) (w343542 g *ᵥ c) ^ T.k := fun g hg => by
      obtain ⟨g, rfl⟩ := (o.inj.2 g).2 (w701186.w535198 hg.1)
      obtain ⟨π, p, -⟩ := (w633122 T).2.1 g
      have can := o.can.1 g⁻¹
      choose Z w512847 using fun i : Fin (K.N + 1) => w925012.ex μ (w933127 o (can.2.1 1 _ (m.w617143 (I (i.cast (congrArg (· + 1) h))))))
      obtain ⟨w119405, w513829⟩ := w925012.ex μ (w933127 o (can.2.1 _ _ w903079))
      have q := hl (fun i => (T.ρ g⁻¹).toRingEquiv (m.z (I i))) _ (fun b => π (t b)) Z w119405 (fun i => can.2.1 1 _ (m.w617143 _))
        ((map_ne_zero_iff _ (T.ρ g⁻¹).toRingEquiv.injective).2 z0) (can.2.1 _ _ w903079)
        (fun b => (p _).trans (by rw [ht, map_div₀]; exact congrArg₂ _ (w584038 _ _) (w584038 _ _)))
        (by rw [can.2.2 t (fun b => π (t b)) fun b => p _, ← w584038 _ (m.J I), ← w584038 _ (m.z (I 0)), e, map_mul, map_pow]) w512847 w513829
      have v : w320023 o (T.ρ g⁻¹ (m.J I)) c = _ :=
        (w513829 c w766565).2.symm.trans ((congrArg (μ.val c) q).trans (w820043.mul w766565 ⟨r (), rfl⟩ ((w925012.v778588 w512847).pow T.k c w766565)).2)
      have w := (w624951.P.w072504 K.tow122178 (fun i x hx => eq_div_of_mul_eq (pow_ne_zero _ (w624951.P.w542547 cn hg.1 hx))
        (w513848 (o := o) g (m.w617143 (I (i.cast (congrArg (· + 1) h)))) hx)) w766565).trans
        (w624951.P.w147461 K.tow122178 hc ce cn (k := T.k * 1) hg.1 w766565 fun i => (w933127 o (m.w617143 (I (i.cast (congrArg (· + 1) h))))).1)
      have w' := (eq_div_iff (pow_ne_zero _ (w624951.P.w542547 cn hg.1 w766565))).1 w
      have ex : T.k * (T.k * (T.n + 1) + 1) = ((K.N + 1) * (T.k * 1) + 1) * T.k := by rw [h]; ring
      rw [← w513848 g w903079 w766565, v, ex, pow_mul, mul_assoc, ← mul_pow]
      exact congrArg (fun s => μ.val c l * s ^ T.k) w'
    obtain ⟨Y, hY, -, w445233⟩ := (hc D.n D.L c (v783488.w851393.w959996 w766565)).2.2.2.2.2.1 y ((ce D c w766565).1.ge hy)
    have cl := mem_closure_image (f := fun g : w427199 D.n ℝ => g *ᵥ c) (continuous_id.matrix_mulVec continuous_const).continuousAt
      ((el D).2.2.2.1 c w766565 Y ((ce D c w766565).2.1.le hY))
    rw [← w445233] at cl
    choose Z w512847 using fun i : Fin (K.N + 1) => w925012.ex μ (w933127 o (m.w617143 (I (i.cast (congrArg (· + 1) h)))))
    obtain ⟨W, w247127, w187560⟩ := w699435 w457948 fun i => ⟨_, w933127 o (m.w617143 _), w512847 i⟩
    have hG := (w902096 D).sub_mem (w933127 o w903079) ((w902096 D).mul_mem ((w902096 D).algebraMap_mem (μ.val c l)) ((w902096 D).pow_mem
      (v783488.w505966.w887782 w247127 fun y hy => (w925012.v778588 w512847 y hy).2.symm.trans (w187560 y hy).2) T.k))
    refine sub_eq_zero.1 (isClosed_singleton.closure_subset_iff.2 ?_
      (((w964983.P.w054161 K.tow122178 hG.1 y hy).mono ?_).mem_closure_image cl))
    · rintro _ ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      exact sub_eq_zero.2 (w715738 g hg)
    · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact hg.1.2.2.2 c w766565
  refine ⟨μ.val c l, fun z => ?_, main⟩
  obtain ⟨I, p, -⟩ := m.w729444 (o.sec c)
  exact p (by rw [map_mul, show T.ev (o.sec c) (m.J I) = 0 from (main I c w766565).trans (by rw [z, zero_mul]), mul_zero])
end w399838.C.w872037
