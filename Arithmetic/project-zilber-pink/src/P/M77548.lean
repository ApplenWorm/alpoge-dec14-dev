import P.M46424
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w960598
open NumberField w581521.w933418 w128585
open MvPolynomial hiding constantCoeff
open Subring (inclusion)
open Ideal (span mem_span_singleton)
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {l N p : ℕ} {H : w692049.w555103 s.N l} {v : v921748 p} {y : w295602 D.n ℝ}
  {i : Fin (C.r 3)} {j : Fin W.n} {κ : 𝓞 K →+* v.V}

theorem w933283 {h} : w265173 v C h y ↔ ∃ i, ∃ c : w151962 v C i y, IsUnit (eval (fun l => (⟨_, c.2.2.1 l⟩ : v.V)) h) := exists_congr fun i =>
  exists_prop.symm.trans (exists_congr fun c => by
    rw [v.V.valuation_eq_one_iff, ← aeval_eq_eval]
    exact (congrArg (v.V.valuation · = 1) (aeval_algebraMap_apply ℂ (fun l => (⟨_, c.2.2.1 l⟩ : v.V)) h)).to_iff)
theorem w758666 (c : w151962 v C i y) : (⟨_, c.2.2.1 i⟩ : v.V) = 1 := Subtype.ext (div_self c.2.1)
variable (A : W.w706838 H N)
include A
theorem w866424 (k : ∀ a, (κ a : ℂ) = (a : K)) (c : w151962 v C i y) (G) :
    W.w820043 y (eval₂ W.κ (W.f i) G) (eval₂ κ (fun l => ⟨_, c.2.2.1 l⟩) G : v.V) := by
  induction G using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C, k]; exact A.w289787 c.1 a
  | add _ _ a b => rw [eval₂_add, eval₂_add]; exact a.add b
  | mul_X _ l a => rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; exact a.mul (A.w674406 c.1 c.2.1 l)
theorem w676138 (b : W.S j) : ∃ (d : ℕ) (G : MvPolynomial _ (𝓞 K)) (u : W.S j), IsUnit u ∧ (G * W.U j).IsHomogeneous d ∧
    (u * b).1 = eval₂ W.κ (W.f (W.i j)) (G * W.U j) := by
  have n : (N : W.F) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have n' := (A.gen j).2.1
  have m : W.h (W.i j) j 1 ∈ (eval₂Hom W.κ (W.f (W.i j))).range := ⟨W.U j, rfl⟩
  obtain ⟨k, G, e⟩ := (A.w842204 (S := w661122 _ _ (mul_mem (natCast_mem _ N) m))).2 ⟨⟨fun a => w151181 _ ⟨.C a, eval₂_C _ _ _⟩,
    fun l => w151181 _ ⟨X l, eval₂_X _ _ _⟩⟩, ⟨1, by rwa [pow_one, mul_comm, inv_mul_cancel_left₀ n]⟩,
    1, by rw [pow_one, mul_inv_cancel_right₀ n']; exact natCast_mem _ N⟩ b.2
  obtain ⟨d, G', g, e'⟩ := w475112 W.κ (W.f (W.i j)) (i := W.i j) (div_self (A.w096560 j)) G
  obtain ⟨d', g'⟩ := (A.gen j).2.2.1
  obtain ⟨-, u, u'⟩ := (A.w842204 (j := j)).1 le_rfl
  have w := IsUnit.of_mul_eq_one (a := (⟨_, A.w612190 j⟩ : W.S j)) ⟨_, u'⟩ (Subtype.ext (mul_inv_cancel₀ n'))
  refine ⟨_, G', _, w.mul (((IsUnit.of_mul_eq_one (a := (N : W.S j)) ⟨_, u⟩ (Subtype.ext (mul_inv_cancel₀ n))).mul w).pow k), g.mul g', ?_⟩
  rw [eval₂_mul, mul_comm (eval₂ _ _ G'), show eval₂ _ _ G' = _ from e'.trans e, mul_assoc]
  rfl
variable [Fact p.Prime] (P : W.w022746 N v)
include P
theorem w373349 (w278648 : w877933) (w511153 : w696546) (w731930 : w982116) (sat : w404137) {r m₀ c} (de : v527894 v C r m₀ c ⊤) : ∀ a ∈ W.v117384 v 3, ∀ i f, v209447 a i f →
    ∀ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) ℤ), h.IsHomogeneous k → (∃ y, w265173 v C (h.map (Int.castRingHom _)) y) →
      ¬ (p : a.R) ∣ aeval f h := by
  rintro a ⟨R, _, δ, ι, h⟩ i f cf k Q hQ ⟨y₀, u₀⟩ w269440
  have ev : ∀ {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) x c x', (∀ l, g (x l) = c * x' l) → g (aeval x Q) = c ^ k * aeval x' Q :=
    fun g x c x' e => (DFunLike.congr_fun (comp_aeval x g.toIntAlgHom) Q).trans ((congrArg (aeval · Q) (funext e)).trans (w890153 hQ _ c x'))
  obtain ⟨q, hq⟩ := h.cp.2.2.2 _ ((ev (ι.comp δ.φ) _ _ _ (co A P sat h cf)).symm ▸ w269440.mul_left _ : _ ∣ (ι.comp δ.φ) _)
  have pr := (Ideal.Quotient.isDomain_iff_prime _).1 δ.w779923.2.2
  obtain ⟨b, w747348, w583709⟩ := (w511153 _ Unit (fun _ => R) (fun _ => δ.φ) fun _ => w368920 A w278648 δ).1 () 1 _ pr pr.one_notMem
  obtain ⟨x, y₁, t, u⟩ := (w731930 _ _ _ _ W _ H N A p v P _ R δ).2.2.2 R (.id R) δ.w779923 _ (mt mem_span_singleton.2 w747348)
  replace t : W.w300491 y₁ (w427383 v (x.comp δ.φ)) := t.v163401 δ.w797567.le
  obtain ⟨d, G, w, w247127, w187560, w850106⟩ := w676138 A b
  have w392221 : ∀ a, (((x.comp δ.φ).comp (w450000 A _) a : v.V) : ℂ) = (a : K) := fun a => (t _).v584265 (A.w289787 t.v509008 a)
  generalize (x.comp δ.φ).comp (w450000 A _) = κ at w392221
  have w161593 : ∀ y (ε : W.S δ.j →+* v.V) (t : W.w300491 y (w427383 v ε)), ε (w * b) = eval₂ κ (fun l => ⟨_, (A.v157470 t).2.2.1 l⟩) (G * W.U δ.j) :=
    fun y ε t => Subtype.ext ((t _).v584265 (w850106 ▸ w866424 A w392221 (A.v157470 t) _))
  obtain ⟨i₀, c₀, u₀⟩ := w933283.1 u₀
  obtain ⟨_, α, -, -, -, -, u'⟩ := de (k + d) _ _ ((hQ.map _).mul (isHomogeneous_X_pow i₀ d)) ((isHomogeneous_X_pow (W.i δ.j) k).mul (w187560.map κ))
    ⟨y₀, ⟨c₀.1, L.w889875⟩, w933283.2 ⟨i₀, c₀, by rwa [map_mul, map_pow, eval_X, w758666 c₀, one_pow, mul_one]⟩⟩
    ⟨y₁, ⟨t.v509008, L.w889875⟩, w933283.2 ⟨_, A.v157470 t, by
      rw [map_mul, map_pow, eval_X, w758666 (A.v157470 t), one_pow, one_mul, eval_map, ← w161593 _ _ t, map_mul]
      exact (w247127.map _).mul u⟩⟩
  obtain ⟨i₂, c₂, u'⟩ := w933283.1 u'
  rw [map_mul, map_mul, map_mul, eval_map, eval_map, IsUnit.mul_iff, IsUnit.mul_iff, IsUnit.mul_iff] at u'
  obtain ⟨⟨u1, -⟩, -, w780697⟩ := u'
  have w136914 : ∀ a (z : v.V), IsUnit z → W.w820043 (v159054 α c) a z → a⁻¹ ∈ W.w503246 (v159054 α c) v.V.toSubring := fun a z u e => (w529505 c₂.1).2
    ⟨_, map_units_inv v.V.subtype u.unit ▸ u.unit⁻¹.1.2, A.v308409 e (u.map v.V.subtype).ne_zero⟩
  obtain ⟨ε, t'⟩ := w051149 v fun _ m => (w529505 c₂.1).1 (A.w262106 w150567 ((A.reg _ c₂.1 _).1 c₂.2.1).1
    (fun a => (w529505 c₂.1).2 ⟨_, (κ a).2, (w392221 a).symm ▸ A.w289787 c₂.1 a⟩) (w136914 _ N (map_natCast (x.comp δ.φ) N ▸ (IsUnit.of_mul_eq_one
      ⟨_, (A.w842204.1 le_rfl).2.1⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))).map _) (w850069 c₂.1 N))
    (fun l => (w529505 c₂.1).2 ⟨_, c₂.2.2.1 l, A.w674406 c₂.1 c₂.2.1 l⟩)
    (w136914 _ _ (isUnit_of_mul_isUnit_right (eval₂_mul κ _ ▸ w780697)) (w866424 A w392221 c₂ _)) (A.w675509.ge m))
  have c₃ := A.v157470 t'
  have sc : ∀ l, (⟨_, c₃.2.2.1 l⟩ : v.V) = ⟨_, c₃.2.2.1 i₂⟩ * ⟨_, c₂.2.2.1 l⟩ := fun l =>
    Subtype.ext ((mul_comm _ _).trans (div_mul_div_cancel₀ c₂.2.1)).symm
  have w144888 := IsUnit.of_mul_eq_one _ ((sc _).symm.trans (w758666 c₃))
  let ρ := (algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField v.V))).comp (IsLocalRing.residue v.V)
  have ub : IsUnit (ε (w * b)) := by rw [w161593 _ ε t', funext sc, w890153 w187560]; exact (w144888.pow d).mul w780697
  obtain ⟨z, e, -⟩ := w583709 _ (ρ.comp ε) ((isUnit_of_mul_isUnit_right (map_mul ε w b ▸ ub)).map ρ).ne_zero
  refine (((w144888.pow k).mul u1).map ρ).ne_zero ((congrArg ρ (ev ε (w085608 A _) _ _ fun l => (Subtype.ext ((t' _).v584265
    (A.w674406 c₃.1 c₃.2.1 l))).trans (sc l))).symm.trans ((DFunLike.congr_fun e _).symm.trans ((congrArg z hq).trans ?_)))
  rw [map_mul, map_natCast, ← map_natCast ρ, RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff _).2 ((v.V.valuation_lt_one_iff _).2
    (by simpa using v.lt)), map_zero, zero_mul]
omit A P

open MvPowerSeries (constantCoeff) in
theorem w858088 (w278648 : w877933) (w619158 : w942839) (w511153 : w696546) (w731930 : w982116) (sat : w404137) : w600746 := fun D C s K W _ H N A p _ v P T o m e r m₀ c w265582 w592866 de w583643 =>
  ⟨w373349 A P w278648 w511153 w731930 sat de, by
  rintro a ⟨R, _, δ, ι, h⟩ i f cf x y E I τ on w130284
  obtain ⟨τ', t1, t2⟩ := w265582 y τ w130284.2.2.1
  have t : W.w300491 (o.pr y) (w427383 v ((x.comp ι).comp δ.φ)) := ((h.on _ _ _).1 on).1.v163401 δ.w797567.le
  let μ := MvPowerSeries.map (σ := Fin (T.n + 1)) v.V.subtype
  let θ := τ'.comp (inclusion t.le)
  have cc : ∀ a, constantCoeff (θ a) = x (ι (δ.φ a)) := fun a => (t1 _).trans (t a).2.2
  have w001209 : ∀ l, θ (w085608 A _ l) * τ (m.z (e (W.i δ.j))) = τ (m.z (e l)) := fun l =>
    ((t2 _ (A.v157470 t).2.1).2 1 l (inclusion t.le (w085608 A _ l)) (by rw [map_one]; rfl)).trans (by simp)
  have w510753 : ∀ l, τ (m.z l) ∈ μ.range := fun l => ⟨fun d => ⟨_, w583643 y I τ w130284 l d⟩, rfl⟩
  obtain ⟨⟨w011396, χ, m1, w066881⟩, -, w525304, -⟩ := w130284
  obtain ⟨l₀, w894543⟩ := Finsupp.support_nonempty_iff.2 fun z : χ = 0 => m.w872670.1.ne' ((m.w872670.2 χ m1).symm.trans (z ▸ map_zero _))
  obtain ⟨l₀, rfl⟩ := w592866 l₀
  have u : IsUnit (∏ i ∈ χ.support, (⟨_, w011396 i⟩ : v.V) ^ χ i) := (v.V.valuation_eq_one_iff _).2 (by simpa [w397618.w534253.w558391.v454453, Finsupp.prod] using w066881)
  replace u := (isUnit_pow_iff (Finsupp.mem_support_iff.1 w894543)).1 (IsUnit.prod_iff.1 u _ w894543)
  rw [show (⟨_, w011396 (e l₀)⟩ : v.V) = x (ι (δ.φ (w085608 A _ l₀))) * ⟨_, w011396 _⟩ from Subtype.ext ((w525304 _).symm.trans
    ((congrArg constantCoeff (w001209 l₀)).symm.trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) (cc _) (w525304 _)))))] at u
  obtain ⟨w, hw⟩ := (isUnit_of_mul_isUnit_right u).exists_left_inv
  let Y := (μ.range.comap θ).map (W.S δ.j).subtype
  have w456038 : ∀ a, W.κ a ∈ Y := fun a => ⟨w450000 A _ a, ⟨.C _, (MvPowerSeries.map_C _ _).trans ((congrArg _ (cc _).symm).trans
    (w219607 (w614332 (θ.comp (w450000 A _)) (RingOfIntegers.isIntegral a))))⟩, rfl⟩
  have w475049 : ∀ l, W.f (W.i δ.j) l ∈ Y := fun l => ⟨w085608 A _ l, w618753 Subtype.val_injective (w510753 _) w
    ((w525304 _).symm ▸ congrArg Subtype.val hw) ((w001209 l).symm ▸ w510753 _), rfl⟩
  have w303567 : ∀ a ∈ Y, a ≠ 0 → a⁻¹ ∈ W.S δ.j → a⁻¹ ∈ Y := by
    rintro _ ⟨a, u, rfl⟩ n k
    have q : θ ⟨_, k⟩ * θ a = 1 := (map_mul _ _ _).symm.trans ((congrArg θ (Subtype.ext (inv_mul_cancel₀ n))).trans (map_one θ))
    exact ⟨⟨_, k⟩, w618753 Subtype.val_injective u _ (cc _ ▸ (map_mul _ _ _).symm.trans ((congrArg constantCoeff q).trans (map_one _)))
      (q.symm ▸ one_mem _), rfl⟩
  obtain ⟨-, u1, w780697⟩ := (A.w842204 (j := δ.j)).1 le_rfl
  obtain ⟨ε, q⟩ := w055653 μ (fun _ _ e => MvPowerSeries.ext fun d => Subtype.ext (congrFun e d)) θ fun a => by
    obtain ⟨b, u, e⟩ := A.w842204.2 ⟨⟨w456038, w475049⟩, w303567 _ (natCast_mem _ N) (Nat.cast_ne_zero.2 A.fin.2.2.1.ne') u1,
      w303567 _ (v132512 w456038 w475049 _) (A.gen _).2.1 w780697⟩ a.2
    exact (Subtype.ext e : b = a) ▸ u
  obtain ⟨Θ, rfl, e2⟩ := w095358 (w368920 A w278648 δ) ε (x.comp ι) fun a => Subtype.ext ((congrArg constantCoeff (q a)).trans (cc a))
  obtain ⟨Θ, rfl, -⟩ := up w619158 h Θ (by rw [w145145, ← map_natCast MvPowerSeries.C]; exact w380013.w442963.w998815 P.pr.2.2.1)
  obtain rfl : constantCoeff.comp Θ = x := (up w619158 h _ P.pr.2.2.1).unique e2 rfl
  have q' : ∀ l, θ (w085608 A _ l) = θ (w085608 A _ i) * (μ.comp Θ) (f l) := fun l => by
    rw [← q, ← q]; exact (congrArg (μ.comp Θ) (co A P sat h cf l)).trans (map_mul _ _ _)
  exact ⟨μ.comp Θ, fun r => ⟨fun d => (Θ r d).2, rfl⟩, fun j l => by rw [← w001209 l, ← w001209 j, q' l, q' j]; ring⟩⟩

end w581521.w167885.w960598
