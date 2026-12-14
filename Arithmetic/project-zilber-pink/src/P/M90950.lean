import P.M62999
import P.M48252
import P.M66537

set_option autoImplicit false
noncomputable section
namespace w581521.w245920.U
open Cardinal Polynomial Filter Function Topology IsLocalRing
open scoped PowerSeries
open w692049 (w793557)
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝕎" => WittVector p

def V (v : w793557 p) : ValuationSubring ℂ where
  carrier := {x | v.ν x ≤ 1}
  mul_mem' a b := (map_mul _ _ _).trans_le (mul_le_one₀ a (v.ν.nonneg _) b)
  one_mem' := (map_one v.ν).le
  add_mem' a b := (v.w173738 _ _).trans (max_le a b)
  zero_mem' := (map_zero v.ν).trans_le zero_le_one
  neg_mem' a := (v.ν.map_neg _).trans_le a
  mem_or_inv_mem' x := (le_total (v.ν x) 1).imp_right fun c => (map_inv₀ v.ν x).trans_le (inv_le_one_of_one_le₀ c)
abbrev w392221 (v : w793557 p) := ResidueField (V v)
variable {v : w793557 p}
theorem w575353 (x : V v) : residue (V v) x = 0 ↔ v.ν x < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
  refine ⟨fun n => not_le.1 fun c => n (IsUnit.of_mul_eq_one ⟨(x : ℂ)⁻¹, (map_inv₀ v.ν _).trans_le (inv_le_one_of_one_le₀ c)⟩
    (Subtype.ext (mul_inv_cancel₀ (v.ν.pos_iff.1 (one_pos.trans_le c))))), fun c u => ?_⟩
  obtain ⟨y, e⟩ := u.exists_right_inv
  exact ((mul_le_of_le_one_right (v.ν.nonneg _) y.2).trans_lt c).ne
    ((map_mul _ _ _).symm.trans ((congrArg v.ν (congrArg Subtype.val e)).trans (map_one _)))
theorem v385814 (x y : V v) : residue (V v) x = residue (V v) y ↔ v.ν (x - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub, w575353]; rfl
theorem w460362 : residue (V v) p = 0 := (w575353 _).2 ((congrArg v.ν (map_natCast (V v).subtype p)).trans_lt (v.hp.2.trans_lt w891789))
instance w127399 : CharP (w392221 v) p := (CharP.charP_iff_prime_eq_zero hp.out).2 ((map_natCast _ p).symm.trans w460362)
instance v207062 : IsAlgClosed (w392221 v) := .of_exists_root _ fun q m i => by
  obtain ⟨q, rfl, d, m'⟩ := lifts_and_degree_eq_and_monic (mem_lifts_of_surjective residue_surjective q) m
  obtain ⟨a, e⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (algebraMap (V v) ℂ) Subtype.val_injective q
    (d.trans_ne (degree_pos_of_irreducible i).ne')
  obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V v) (K := ℂ)).1 ⟨q, m', e⟩
  rw [eval₂_at_apply] at e
  exact ⟨residue _ a, by rw [eval_map, eval₂_at_apply, show q.eval a = 0 from Subtype.ext e, map_zero]⟩
theorem w188865 (O : ValuationSubring ℂ) : #(ResidueField O) ≤ 𝔠 :=
  (mk_le_of_surjective residue_surjective).trans ((mk_subtype_le _).trans_eq mk_complex)
variable (u : w938593 p)
theorem v568159 (a : ℂ) : (∃ x, u.W.subtype x = a) ↔ a ∈ u.K ∧ u.v.ν a ≤ 1 :=
  Iff.trans ⟨fun ⟨x, e⟩ => e ▸ x.2, fun c => ⟨⟨a, c⟩, rfl⟩⟩ (u.hW a)
theorem w824676 (a : u.W) : u.v.ν a < 1 ↔ (p : u.W) ∣ a := by
  have := w454593 u.W.subtype_injective u.v.hp.2 (v568159 u) 1 a
  rw [pow_one, pow_one] at this
  exact ⟨fun c => this.2 (u.w420516.1 _ ((u.hW _).1 a.2).1 c), fun c => (this.1 c).trans_lt w891789⟩
theorem v844889 : ∃ θ : 𝕎 (w392221 u.v) →+* V u.v, (∀ x, residue _ (θ x) = x.coeff 0) ∧ ∀ a, (∃ x, (θ x : ℂ) = a) ↔ a ∈ u.W := by
  have := w214205 u.W.subtype_injective u.v.hp.2 (v568159 u) u.v.w173738 fun x a b => (u.w619158 x b).imp fun _ c => ⟨c.2 a, c.1⟩
  let i : u.W →+* V u.v := u.W.subtype.codRestrict (V u.v) fun a => ((u.hW _).1 a.2).2
  obtain ⟨θ, a, b⟩ := w665400 (p := p) ((residue _).comp i) (fun b => by
    obtain ⟨x, rfl⟩ := residue_surjective b
    obtain ⟨c, c1, c2⟩ := u.w420516.2 x x.2
    exact ⟨⟨c, (u.hW c).2 ⟨c1, sub_sub_cancel x.1 c ▸ sub_mem x.2 (show x.1 - c ∈ V u.v from c2.le)⟩⟩,
      ((v385814 _ _).2 c2).symm⟩) fun a => (w575353 _).trans (w824676 u a)
  exact ⟨i.comp θ, b, fun c => ⟨fun ⟨x, e⟩ => e ▸ (θ x).2, fun d => (a ⟨c, d⟩).imp fun _ => congrArg Subtype.val⟩⟩
variable {k K : Type} [Field k] [CharP k p] [PerfectRing k p] [NontriviallyNormedField K]
theorem w397363 [Algebra (𝕎 k) K] [IsFractionRing (𝕎 k) K] (h : w654877 p (w085426 K) (algebraMap (𝕎 k) K)) (θ : 𝕎 k →+* ℂ)
    (t : ∀ a, (∃ x, θ x = a) ↔ a ∈ u.W) : ∃ f : K →+* ℂ, (∀ x, f (algebraMap _ K x) = θ x) ∧ (∀ a, u.v.ν (f a) = ‖a‖) ∧
      ∀ a, (∃ b, f b = a) ↔ a ∈ u.K := by
  have m := fun x => (u.hW _).1 ((t _).1 ⟨x, rfl⟩)
  obtain ⟨f, a, b⟩ := w793138 (w085426 K) u.v.ν θ (w654877.eq ⟨u.v.hp.2, fun x => (m x).2⟩ h)
  refine ⟨f, a, b, fun c => ⟨?_, fun d => ((V u.v).mem_or_inv_mem c).elim (fun e => ((t c).2 ((u.hW c).2 ⟨d, e⟩)).elim
    fun x w => ⟨_, (a x).trans w⟩) fun e => ((t _).2 ((u.hW _).2 ⟨inv_mem d, e⟩)).elim fun x w =>
      ⟨(algebraMap _ K x)⁻¹, by rw [map_inv₀, a, w, inv_inv]⟩⟩⟩
  rintro ⟨c, rfl⟩
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝕎 k) c
  rw [map_div₀, a, a]
  exact div_mem (m x).1 (m y).1
theorem w177245 [IsUltrametricDist K] [CompleteSpace K] (u' : w938593 p) {f g : K →+* ℂ} (f1 : ∀ a, u.v.ν (f a) = ‖a‖)
    (f2 : ∀ a, (∃ b, f b = a) ↔ a ∈ u.K) (g1 : ∀ a, u'.v.ν (g a) = ‖a‖) (g2 : ∀ a, (∃ b, g b = a) ↔ a ∈ u'.K) :
    ∃ τ, v463352 u u' τ ∧ ∀ a, τ (f a) = g a := by
  have w807418 : ∀ (u : w938593 p) (f : K →+* ℂ), (∀ a, (∃ b, f b = a) ↔ a ∈ u.K) → ∀ (C : Type) [NormedField C] (J : ℂ ≃+* C),
      (∀ a, ‖J a‖ = u.v.ν a) → Dense (w851393 (J.toRingHom.comp f)) := fun u f c C _ J e a => Metric.mem_closure_iff.2 fun ε l => by
    obtain ⟨a, rfl⟩ := J.surjective a
    obtain ⟨b, w747348, w583709⟩ := u.den a ε l
    exact ⟨J b, w851393.map (w851393.v376620 w747348 fun x => (c x).2) J.toRingHom, by rwa [dist_eq_norm, ← map_sub, e]⟩
  obtain ⟨C, _, _, _, J, e⟩ := v452872 u.v.ν fun x c => (u.w619158 x c).imp fun _ => And.left
  obtain ⟨C', _, _, _, J', e'⟩ := v452872 u'.v.ν fun x c => (u'.w619158 x c).imp fun _ => And.left
  obtain ⟨T, a, b⟩ := ext (J.toRingHom.comp f) (J'.toRingHom.comp g) (fun x => (e _).trans (f1 x)) (fun x => (e' _).trans (g1 x))
    (w807418 u f f2 C J e) (w807418 u' g g2 C' J' e')
  obtain ⟨τ, c, d⟩ : ∃ τ : w509195, (∀ x, u'.v.ν (τ x) = u.v.ν x) ∧ ∀ x, τ (f x) = g x := ⟨J.trans (T.trans J'.symm), fun x =>
    (e' _).symm.trans ((congrArg norm (J'.apply_symm_apply _)).trans ((a _).trans (e x))), fun x => J'.symm_apply_eq.2 (b x)⟩
  exact ⟨τ, ⟨c, fun x => (g2 _).symm.trans (Iff.trans (exists_congr fun y => by rw [← d, τ.injective.eq_iff]) (f2 x))⟩, d⟩
theorem w754871 {R : Type} [CommRing R] (f : R⟦X⟧) : (p : R⟦X⟧) ∣ f ↔ ∀ n, (p : R) ∣ PowerSeries.coeff n f := by
  rw [← map_natCast (PowerSeries.C (R := R))]
  refine ⟨fun ⟨g, e⟩ n => ⟨_, by rw [e, PowerSeries.coeff_C_mul]⟩, fun h => ?_⟩
  choose g e using h
  exact ⟨.mk g, PowerSeries.ext fun n => by rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, e]⟩
theorem card {e : u.W⟦X⟧ →+* ℂ} {u' : w938593 p} {s : ℂ →+* ℂ} (h : w043453 u e u' s) : #(w392221 u'.v) = 𝔠 := by
  classical
  refine (w188865 _).antisymm (mk_set_nat.ge.trans (mk_le_of_injective (f := fun T : Set ℕ => residue (V u'.v)
    ⟨s (e (.mk fun n => if n ∈ T then 1 else 0)), ((u'.hW _).1 (h _).1).2⟩) fun T T' c => Set.ext fun n => ?_))
  have := (w824676 u _).2 ((w754871 _).1 ((h _).2.1 ((congrArg u'.v.ν (map_sub (s.comp e) _ _)).trans_lt ((v385814 _ _).1 c))) n)
  rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
  by_cases a : n ∈ T <;> by_cases b : n ∈ T' <;> simp [a, b] at this ⊢
theorem w552997 : w247135 := fun p _ u e u' u'' s' s'' κ _ a b g' g'' l h => by
  have : Countable (MvPolynomial κ ℤ) := inferInstanceAs (Countable (AddMonoidAlgebra ℤ (κ →₀ ℕ)))
  have w595371 : ∀ (v : w793557 p) (a : κ → V v) (G : MvPolynomial κ ℤ), ((residue (V v)).comp (MvPolynomial.aeval a).toRingHom) G = 0 ↔
      v.ν (MvPolynomial.aeval (fun i => (a i : ℂ)) G) < 1 := fun v a G => (w575353 _).trans (iff_of_eq (congrArg (v.ν · < 1)
        (MvPolynomial.comp_aeval_apply a (V v).subtype.toIntAlgHom G)))
  obtain ⟨a, rfl⟩ : ∃ x : κ → V u'.v, (fun i => (x i : ℂ)) = a := ⟨fun i => ⟨_, (l i).1⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ x : κ → V u''.v, (fun i => (x i : ℂ)) = b := ⟨fun i => ⟨_, (l i).2⟩, rfl⟩
  obtain ⟨ρ, hρ⟩ := v939934 (card u g') (card u g'') _ _ fun G => (w595371 _ a G).trans ((h G).trans (w595371 _ b G).symm)
  obtain ⟨θ, t1, t2⟩ := v844889 u'
  obtain ⟨θ', w823203, w748634⟩ := v844889 u''
  obtain ⟨K, _, _, _, _, _, w⟩ := v694444 p (w392221 u'.v)
  obtain ⟨f, w085608, f1, f2⟩ := w397363 u' w ((V u'.v).subtype.comp θ) t2
  obtain ⟨g, w586492, g1, g2⟩ := w397363 u'' w (((V u''.v).subtype.comp θ').comp (WittVector.map ρ.toRingHom)) fun c =>
    ((WittVector.map_surjective ρ.toRingHom ρ.surjective).exists (p := fun x => (θ' x : ℂ) = c)).symm.trans (w748634 c)
  obtain ⟨τ, c, d⟩ := w177245 u' u'' f1 f2 g1 g2
  refine ⟨τ, c, fun i => ?_⟩
  have x1 := (v385814 _ _).1 (t1 (WittVector.teichmuller p (residue _ (a i)))).symm
  have w838305 := (v385814 _ (b i)).1 ((w823203 (WittVector.map ρ.toRingHom (WittVector.teichmuller p (residue _ (a i))))).trans
    ((congrArg (fun z => ρ (residue _ z)) (MvPolynomial.aeval_X a i)).symm.trans ((hρ (.X i)).trans
      (congrArg (residue _) (MvPolynomial.aeval_X b i)))))
  rw [← c.1, map_sub, show τ (θ _) = _ from (congrArg τ (w085608 _)).symm.trans ((d _).trans (w586492 _))] at x1
  exact (congrArg u''.v.ν (sub_add_sub_cancel _ _ _)).symm.trans_lt ((u''.v.w173738 _ _).trans_lt (max_lt x1 w838305))

def pull (τ : w509195) : w938593 p where
  v := ⟨u.v.ν.comp (f := τ.toRingHom) τ.injective, τ.trans (u.v.σ.trans τ.symm), fun a b => (congrArg u.v.ν (map_add τ a b)).trans_le
    (u.v.w173738 _ _), ⟨hp.out, (congrArg u.v.ν (map_natCast τ p)).trans u.v.hp.2⟩, fun a => ⟨(congrArg u.v.ν
      (τ.apply_symm_apply _)).trans (u.v.fr _).1, fun c => (congrArg u.v.ν (by simp)).trans_lt ((u.v.fr (τ a)).2 c)⟩⟩
  K := u.K.comap τ.toRingHom
  W := u.W.comap τ.toRingHom
  j := τ.symm.toRingHom.comp u.j
  hW a := u.hW (τ a)
  hj a := ⟨(congrArg (· ∈ u.K) (τ.apply_symm_apply _)).mpr (u.hj a).1, (congrArg u.v.ν (τ.apply_symm_apply _)).trans (u.hj a).2⟩
  w619158 x c := (τ.surjective.exists.1 (u.w619158 (fun i => τ (x i)) (c.congr fun _ => congrArg u.v.ν (map_sub τ _ _)))).imp fun _ d =>
    ⟨d.1.congr fun _ => congrArg u.v.ν (map_sub τ _ _).symm, d.2⟩
  w420516 := ⟨fun a => u.w420516.1 (τ a), fun a c => (τ.surjective.exists.1 (u.w420516.2 (τ a) c)).imp fun b d =>
    ⟨d.1, (congrArg u.v.ν (map_sub τ a b)).trans_lt d.2⟩⟩
  den a ε l := (u.den (τ a) ε l).elim fun b d => ⟨τ.symm b, w851393.to (w851393.map (w851393.v376620 (f := u.K.subtype) d.1 fun x m => ⟨⟨x, m⟩, rfl⟩)
    τ.symm.toRingHom) fun x => (congrArg (· ∈ u.K) (τ.apply_symm_apply _)).mpr x.2, (congrArg u.v.ν (by simp)).trans_lt d.2⟩
  w007366 a := (iff_of_eq (congrArg (· ∈ u.K) (τ.apply_symm_apply _))).trans (u.w007366 (τ a))
theorem v807956 (w644784 : w380013.w460388) (e : w380013.Loc p) : ∃ u : w938593 p, u.v = e.v ∧ u.K = e.K := by
  obtain ⟨_, J, w513829⟩ := e.cp
  obtain ⟨⟨-, m, d⟩, -, -, -, -, -, r, -⟩ := w644784.2 p e
  obtain ⟨j, hj⟩ : ∃ j : ℚ_[p] →+* ℂ, j = (J.symm.toRingHom.comp (algebraMap (PadicAlgCl p) ℂ_[p])).comp (algebraMap ℚ_[p] _) :=
    ⟨_, rfl⟩
  have n : ∀ a, e.v.ν (j a) = ‖a‖ := fun a => by
    rw [w513829, hj]; exact (congrArg norm (J.apply_symm_apply _)).trans (PadicComplex.norm_extends' p a)
  have w148712 : ∀ a, j a ∈ e.K := fun a => (e.hK.2 _).2 fun ε l => (Padic.rat_dense p a l).elim fun q c =>
    ⟨q, SubfieldClass.ratCast_mem _ q, by rwa [← map_ratCast j, ← map_sub, n]⟩
  refine ⟨⟨e.v, e.K, e.K.toSubring ⊓ (V e.v).toSubring, j, fun _ => Iff.rfl, fun a => ⟨w148712 a, n a⟩, fun x c => ?_, ⟨fun a b c => ?_,
    fun a c => (r ⟨a, (e.w285451 a).2 c⟩).elim fun b l => ⟨b.1, b.1.2, l⟩⟩, fun a ε l => ?_, fun a => ⟨fun c => ?_, fun c =>
      (congrArg (· ∈ e.K) (e.hK.1 ⟨a, c⟩)).mp (e.σ _).2⟩⟩, rfl, rfl⟩
  · obtain ⟨a, t, -⟩ := w962521 J (c.congr fun _ => w513829 _)
    replace t := t.congr fun _ => (w513829 _).symm
    refine ⟨a, t, fun b => (e.hK.2 _).2 fun ε l => ?_⟩
    obtain ⟨i, w⟩ := (t.eventually_lt_const l).exists
    exact ((e.hK.2 _).1 (b i) ε l).imp fun y z => ⟨z.1, (congrArg e.v.ν (sub_add_sub_cancel a (x i) y)).symm.trans_lt
      ((e.v.w173738 _ _).trans_lt (max_lt ((e.v.ν.map_sub _ _).trans_lt w) z.2))⟩
  · obtain ⟨y, w⟩ := Ideal.mem_span_singleton.1 (d.le (show (⟨⟨a, b⟩, (e.w285451 a).2 c.le⟩ : e.W) ∈ maximalIdeal e.W from fun u =>
      u.exists_right_inv.elim fun y z => ((mul_le_of_le_one_right (e.v.ν.nonneg a) ((e.w285451 _).1 y.2)).trans_lt c).ne
        ((map_mul _ _ _).symm.trans ((congrArg (fun t : e.W => e.v.ν t.1.1) z).trans (map_one _)))))
    rw [show a = (e.ϖ.1 : ℂ) * y.1.1 from congrArg (·.1.1) w, e.hϖ, map_mul, show ((p : e.K) : ℂ) = p from map_natCast e.K.subtype p,
      e.v.hp.2]
    exact mul_le_of_le_one_right (by positivity) ((e.w285451 _).1 y.2)
  · obtain ⟨b, c⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt (J a) l
    exact ⟨J.symm b, w851393.to (w851393.map (f := algebraMap ℚ_[p] (PadicAlgCl p)) (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) b)
      (J.symm.toRingHom.comp (algebraMap (PadicAlgCl p) ℂ_[p]))) (fun x => by rw [← hj]; exact w148712 x), by
        rwa [w513829, map_sub, J.apply_symm_apply, ← dist_eq_norm]⟩
  exact (congrArg (· ∈ e.K) (e.v.σ.injective ((e.hK.1 _).symm.trans
    (congrArg Subtype.val (e.σ.apply_symm_apply ⟨_, c⟩))))).mp (e.σ.symm ⟨_, c⟩).2
theorem w823946 (w644784 : w380013.w460388) : w989905 := by
  have w130284 : Countable (algebraicClosure ℚ ℂ) := ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1).to_subtype
  refine ⟨fun _ _ => v807956 w644784, fun p _ u => ⟨fun τ => ⟨pull u τ, fun _ => rfl, fun _ => Iff.rfl⟩, ⟨V u.v, (congrArg _
    (map_natCast (V u.v).subtype p)).symm.trans_lt (((V u.v).valuation_lt_one_iff p).1 ((residue_eq_zero_iff _).1 w460362))⟩,
    fun _ => Iff.rfl, w214205 (K := ⊤) (V u.v).subtype_injective u.v.hp.2 (fun a => ⟨fun ⟨x, e⟩ => ⟨trivial, e ▸ x.2⟩,
      fun c => ⟨⟨a, c.2⟩, rfl⟩⟩) u.v.w173738 fun x _ c => (u.w619158 x c).imp fun _ d => ⟨trivial, d.1⟩⟩, fun s =>
    (v939934 mk_complex mk_complex (algebraMap (algebraicClosure ℚ ℂ) ℂ) (s.comp (algebraMap _ ℂ)) fun a =>
      (_root_.map_eq_zero s).symm).imp fun τ e a c => e ⟨a, mem_algebraicClosure_iff.2 c⟩, fun O h => ?_⟩
  obtain ⟨s, e⟩ := v602423 (w188865 O) ((residue O).comp ((algebraMap (algebraicClosure ℚ ℂ) ℂ).codRestrict O fun a =>
    ((IsIntegrallyClosed.isIntegral_iff (R := O) (K := ℂ)).1 (IsIntegral.map_of_comp_eq ((Rat.castHom ℂ).codRestrict O h)
      (RingHom.id ℂ) (Subsingleton.elim _ _) (mem_algebraicClosure_iff.1 a.2).isIntegral)).elim fun y w =>
        (congrArg (· ∈ O) w).mp y.2)) (algebraMap _ ℂ) fun a => (_root_.map_eq_zero _).trans (_root_.map_eq_zero _).symm
  exact ⟨s.comp (residue O), fun a c => e ⟨a, mem_algebraicClosure_iff.2 c⟩, fun a =>
    (_root_.map_eq_zero s).trans ((residue_eq_zero_iff (R := O) a).trans (O.valuation_lt_one_iff a))⟩

end w581521.w245920.U
