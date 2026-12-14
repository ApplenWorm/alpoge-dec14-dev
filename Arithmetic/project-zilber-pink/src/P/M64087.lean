import P.M52560
import P.M32929

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace w581521.w245920.v413950
open Matrix MvPolynomial IntermediateField
open w933418 (w940399 v159054 w289150 w132440 v921748 v088177 Lift)
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} [hp : Fact p.Prime] {u u' : w938593 p} {w : v921748 p} {D : w063846} {C : D.v410370}

omit hp in
theorem w267155 {R : Type} [CommRing R] (f : R →+* ℂ) {r : R} (h : IsAlgebraic ℤ r) : IsAlgebraic ℚ (f r) :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (h.algHom f.toIntAlgHom)
theorem w311732 {e : PowerSeries u.W →+* ℂ} {V : ValuationSubring ℂ} (h : ∀ f, e f ∈ V) (i : (p : ℂ)⁻¹ ∈ V) (q : ℚ) : (q : ℂ) ∈ V := by
  obtain ⟨n, t, ht⟩ := (w581521.w476154.G.w621839 u).2 (x := (q.den : u.W)) (Nat.cast_ne_zero.2 q.den_nz)
  have a := congrArg (e.comp PowerSeries.C) ht
  rw [map_mul, map_pow, map_natCast, map_natCast] at a
  rw [Rat.cast_def, ← a, div_eq_mul_inv, mul_inv, ← _root_.inv_pow, ← map_units_inv]
  exact mul_mem (intCast_mem V _) (mul_mem (pow_mem i n) (h _))
theorem w288154 {e : PowerSeries u.W →+* ℂ} (h : ∀ f, IsAlgebraic ℚ (e f) → e f = (PowerSeries.constantCoeff f : u.W).1) {s : ℂ →+* ℂ}
    (g : w043453 u e u' s) (f : ∀ a, IsAlgebraic ℚ a → s a = a) : w580312 u u' := by
  have k : ∀ b : ℤ_[p], IsAlgebraic ℚ (u.j b) → u'.j b = u.j b := fun b a => by
    have t := w220534 (w068083 u') (w215264 u') (fun n => dvd_sub_comm.1 (Ideal.mem_span_singleton.1 (b.appr_spec n)))
      ((s.comp ((e.comp PowerSeries.C).comp (w215264 u))).codRestrict u'.W fun _ => (g _).1)
    have c : e (PowerSeries.C (w215264 u b)) = u.j b := (h _ (w267155 (e.comp PowerSeries.C) ((isAlgebraic_algHom_iff u.W.subtype.toIntAlgHom
      Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 a)))).trans (by rw [PowerSeries.constantCoeff_C]; rfl)
    exact (congrArg Subtype.val t).symm.trans ((congrArg s c).trans (f _ a))
  intro b a
  rcases le_total ‖b‖ 1 with l | l
  · exact k ⟨b, l⟩ a
  · have := k ⟨b⁻¹, (norm_inv b).trans_le (inv_le_one_of_one_le₀ l)⟩ ((map_inv₀ u.j b).symm ▸ a.inv)
    exact inv_injective ((map_inv₀ _ b).symm.trans (this.trans (map_inv₀ _ b)))
def w056596 (D : w063846) (g : w427199 D.n ℤ_[p]) : Prop := ∀ j, ∃ γ ∈ D.w499190 3, ∀ k k', (p : ℤ_[p]) ^ j ∣ g k k' - (γ.1 k k' : ℤ_[p])
omit hp in
theorem w623826 {γ : w473129 D.n} (h : γ ∈ D.w499190 3) : L.w954675 D.L (L.w656176 ℂ γ) := by
  induction h using Subgroup.closure_induction with
  | mem γ h => exact L.w787498 h.1
  | one => exact fun x => by rw [L.w533388, one_mul, mul_one, one_mulVec]
  | mul a b _ _ s t => exact L.w283727 (R := ℂ) a b ▸ s.mul t
  | inv a _ s => exact s.v308409 (L.w619373 a).1
variable {S : w938593 p → (w509195 → w427199 D.n ℤ_[p]) → w427199 D.n ℂ} {Q : MvPolynomial (Fin D.n) ℚ}
theorem w391106 (hS : w476154 S) (i : ∀ γ ∈ D.w499190 3, w231743 Q (w933418.w277309 γ.1)) (q : ℚ_[p]) : ∃ P, ∀ (u : w938593 p) g y θ, w056596 D g → Val C S u y θ →
    ∃ ρ, u.v208099 ∅ ρ ∧ (∀ σ ∈ u.G ∅, ∃ a, w704268 C σ y y a ∧ ∀ b, a * g = g * b → ρ σ = b) ∧ ev u.j P (S u ρ) = aeval θ Q - u.j q := by
  obtain ⟨P, hP⟩ := lam D.L.c (L.w304938 (R := ℚ) D.mem) Q q
  refine ⟨P, fun u g y θ c ⟨_, ρ, m, r, e⟩ => ?_⟩
  have k := w163803 u.v.ν u.j (fun a => (u.hj a).2) D.L.c Q g fun k => let ⟨γ, h, d⟩ := c k; ⟨γ.1, fun x => ⟨w623826 h x, by
    have := i γ h ℂ (algebraMap ℚ ℂ) x
    rwa [show (w933418.w277309 γ.1).map (algebraMap ℚ ℂ) = γ.1.map (Int.cast : ℤ → ℂ) by ext; simp] at this⟩, d⟩
  obtain ⟨g, rfl⟩ := (c 1).elim fun _ h => v791575 h.2
  have r' : u.v208099 ∅ fun σ => g⁻¹.1 * ρ σ * g.1 := ⟨r.1, by simp [r.2.1], fun σ a τ b => by simp [r.2.2.1 σ a τ b, mul_assoc],
    fun ε h => (r.2.2.2 _ (half_pos h)).imp fun b t => ⟨t.1, fun σ a f i i' => by
      have := small g⁻¹.1 g.1 (half_pos h).le (fun i j => (t.2 σ a f i j).le) i i'
      rw [mul_sub, sub_mul, mul_one, g.inv_mul] at this
      exact this.trans_lt (half_lt_self h)⟩⟩
  refine ⟨_, r', fun σ a => ⟨_, m σ a, fun b t => by rw [mul_assoc, t, g.inv_mul_cancel_left]⟩, hP u.j _ _ θ k
    ((g.isUnit.map PadicInt.Coe.ringHom.mapMatrix).map u.j.mapMatrix) ((hS.w358394 u ∅ _ ρ (v729306 g.1) r' r fun σ _ => ?_).trans
      (congrArg (· * _) e))⟩
  refine (map_mul PadicInt.Coe.ringHom.mapMatrix _ _).symm.trans (.trans (congrArg _ ?_) (map_mul PadicInt.Coe.ringHom.mapMatrix _ _))
  rw [mul_assoc, g.mul_inv_cancel_left]
variable {s : v088177} {K : IntermediateField ℚ ℂ} {N : ℕ}
theorem w152994 (w798515 : w568173) {g : w132440 C s K N} {x : g.R →+* ℂ} {y E} (o : g.w662836 x y E) (V : ValuationSubring ℂ) (m : ∀ r, x r ∈ V.toSubring)
    (t : V.toSubring →+* ℂ) (f : w598494 t) (q : ∀ q : ℚ, (q : ℂ) ∈ V) : (∃ y' E', g.w662836 (t.comp (x.codRestrict _ m)) y' E') ∧
    ∀ y' E', g.w662836 (t.comp (x.codRestrict _ m)) y' E' → ∃ c : w427199 D.n ℤ_[p], w056596 D c ∧ ∀ (σ σ' : w509195) a a', (∀ z, σ z ∈ V ↔ z ∈ V) →
      (∀ z z' : V.toSubring, σ z = z' → σ' (t z) = t z') → w704268 C σ y y a → w704268 C σ' y' y' a' → a' * c = c * a :=
  ⟨(g.all _).2 fun a => (f ⟨_, m _⟩ (w267155 (x.comp g.o) a.isIntegral.isAlgebraic)).trans ((g.all x).1 ⟨y, E, o⟩ a),
    fun y' _ o' => w798515 D C p V t y y' g.i (fun j => ⟨_, m (g.f j)⟩) f q (w851343 o).1 (w851343 o').1 fun j =>
      ⟨((g.fr _ _ _ o).2.2.1 j).symm, ((g.fr _ _ _ o').2.2.1 j).symm⟩⟩
variable {𝒢 : Set (w132440 C s K N)} {𝔱 : w508236 D.n} {𝒜 : Set (w289150 w C s 3)}
theorem w013798.w754461 (A : w013798 𝒢 𝔱 𝒜) (w857491 : w353565 u w) (w895915 : w380013.w557007) (w823946 : w989905) (w642907 : w244012) (rep : w007165) (w798515 : w568173) (hS : w476154 S)
    (i : ∀ γ ∈ D.w499190 3, w231743 Q (w933418.w277309 γ.1)) {α : ℤ_[p]} (X : w632472 C S Q (u.j α)) {b} (hb : b ∈ 𝒜) {i₀ f₀} (c₀ : w933418.v209447 b i₀ f₀)
    {e O} (ar : w676963 u e O) {V : ValuationSubring ℂ} (l : O ≤ V.toSubring) {t : V.toSubring →+* ℂ} (w785716 : w598494 t)
    (w654577 : ∀ f (a : V.toSubring), a.1 = e f → t a = (PowerSeries.constantCoeff f : u.W).1)
    (hV : ∀ a, a ∈ V ↔ ∃ b c : O, t (Subring.inclusion l c) ≠ 0 ∧ a * c = b) {q : ℚ_[p]}
    (hq : ∀ (u' : w938593 p) s' (x : b.R →+* u'.W) q', w043453 u e u' s' → w580312 u u' → (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) →
      w503246 C S Q u' (fun l => x (f₀ l)) q' → q' = u'.j q) {y θ} (w761905 : w933418.w605271 w C y) (v : Val C S u y θ) : aeval θ Q = u.j q := by
  obtain ⟨a, ha, g, -, j, x, E, w991681, o⟩ := A.w700060 y w761905
  have w374815 : ∀ r, (x r : ℂ) ∈ u.W := fun r => (u.hW _).2 ⟨(X.w273546 u _).1 fun σ h => congrArg Subtype.val (DFunLike.congr_fun
    (A.v062926 ha w991681.w074208 o (σ.restrict w.V w.V fun z => by rw [w857491, w857491, h.1]).toRingHom (fun z => (w245920.A.v269580 w857491).2 (by
      obtain ⟨c, m, n⟩ := u.w420516.2 z ((w857491 _).1 z.2)
      have := u.v.w173738 (z - c) (-σ (z - c))
      rw [AbsoluteValue.map_neg, h.1, max_self, map_sub, h.2.1 c m, neg_sub, sub_add_sub_cancel] at this
      exact this.trans_lt n)) fun l => Subtype.ext (h.2.1 _ ((congrArg (· ∈ u.K) ((w991681.w074208 x y E o).2 l)).mpr (v.1.2.2 _ _)))) r), (w857491 _).1 (x r).2⟩
  obtain ⟨F, w042989, hF⟩ := (w642907 p u w w857491 _ a.R a.t ⟨a.w589363, a.w619158⟩ (A.dom a ha) a.w368920).2 ((w.V.subtype.comp x).codRestrict u.W w374815)
  have w951878 : ∀ f, e f ∈ V.toSubring := fun f => l ((ar.int _).2 (isIntegral_algebraMap (x := (⟨_, f, rfl⟩ : e.range))))
  have w986238 : ∀ f, IsAlgebraic ℚ (e f) → e f = (PowerSeries.constantCoeff f : u.W).1 := fun f h =>
    (w785716 ⟨_, w951878 f⟩ h).symm.trans (w654577 f _ rfl)
  have x0 : t.comp (((e.comp F).comp j).codRestrict _ fun _ => w951878 _) = w.V.subtype.comp (x.comp j) := RingHom.ext fun r =>
    (w654577 (F (j r)) _ rfl).trans (congrArg Subtype.val (DFunLike.congr_fun w042989 (j r)))
  obtain ⟨E₀, w737203⟩ := w991681 x y E o
  obtain ⟨y₁, E₁, o₁⟩ := (g.all ((e.comp F).comp j)).2 fun c => (w785716 ⟨_, w951878 _⟩ (w267155 (((e.comp F).comp j).comp g.o)
    c.isIntegral.isAlgebraic)).symm.trans ((DFunLike.congr_fun x0 (g.o c)).trans ((g.all _).1 ⟨y, E₀, w737203⟩ c))
  let 𝔽 : Subfield ℂ := ⨅ σ : w612381 e, RingHom.eqLocusField σ.1.toRingHom (RingHom.id ℂ)
  have mF : ∀ z, z ∈ 𝔽 ↔ ∀ σ ∈ w612381 e, σ z = z := fun z => Subfield.mem_iInf.trans Subtype.forall
  have w772004 : ∀ f, e f ∈ 𝔽 := fun f => (mF _).2 fun σ h => h f
  have sF : {σ : w509195 | ∀ z ∈ 𝔽, σ z = z} = w612381 e := Set.ext fun σ => ⟨fun h f => h _ (w772004 f), fun h z m => (mF z).1 m σ h⟩
  have w337609 : e (PowerSeries.C (w215264 u α)) = u.j α := (w986238 _ (w267155 (e.comp PowerSeries.C) ((isAlgebraic_algHom_iff u.W.subtype.toIntAlgHom
      Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 X.al)))).trans (by rw [PowerSeries.constantCoeff_C]; rfl)
  obtain ⟨ρ, w699173, w768456⟩ := (rep D C p).2.2 𝔽 y₁ ⟨(w851343 o₁).1, X.w959335 _ (w337609 ▸ w772004 _), fun k k' => by
    have := (w724553 o₁).v964276 k' k
    rw [w022064] at this
    rw [this]; exact div_mem (w772004 _) (w772004 _)⟩
  rw [sF] at w768456
  replace w699173 : ∀ σ ∈ w612381 e, w704268 C σ y₁ y₁ (ρ σ) := fun σ h => w699173 σ (sF.ge h)
  obtain ⟨P, hP⟩ := w391106 (C := C) hS i q
  obtain ⟨c, cc, hc⟩ := (w152994 (p := p) w798515 o₁ V (fun _ => w951878 _) t w785716 fun r => (hV r).2 ⟨r.num, r.den, by
    rw [map_natCast, map_natCast]; exact Nat.cast_ne_zero.2 r.den_nz, by
      rw [SubringClass.coe_natCast, SubringClass.coe_intCast]; exact_mod_cast r.mul_den_eq_num⟩).2 y E₀ (x0.symm ▸ w737203)
  obtain ⟨ρ₀, r₀, m₀, e₀⟩ := hP u c y θ cc v
  rw [← sub_eq_zero, ← e₀]
  refine hS.w754461 u e O (t.comp (Subring.inclusion l)) ρ ρ₀ P ar ⟨w768456.1, w768456.2.1, fun ε h => (w768456.2.2 ε h).imp fun _ h => ⟨trivial, h.2⟩⟩
    (fun V' m pi σ h n => ?_) (fun f a h => w654577 f _ h) r₀ (fun σ h σ' h' k => ?_) fun u' s' ρ' g' r' k' => ?_
  · obtain ⟨t', ft', z⟩ := w823946.2.2.2 V' (w311732 m pi)
    obtain ⟨⟨y', E', o'⟩, H⟩ := w152994 (p := p) w798515 o₁ V' (fun _ => m _) t' ft' (w311732 m pi)
    obtain ⟨c, cc, hc⟩ := H y' E' o'
    have := hc σ (RingEquiv.refl ℂ) _ 1 (w006465 V' n) (fun a a' q => (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((z (a' - a)).2
      (by rw [AddSubgroupClass.coe_sub, ← q]; exact n _ a.2)))).symm) (w699173 σ h) ⟨fun _ => 1, (C.one y' (w851343 o').1 _ _).2
        ⟨1, one_mem _, by simp [v089970], fun _ _ _ _ => by simp⟩, fun _ k k' => by
          by_cases d : k = k' <;> simp [one_apply, d]⟩
    exact ((cc 1).elim fun _ h => v791575 h.2).mul_left_cancel (by rw [← this, one_mul, mul_one])
  · obtain ⟨a', m', z⟩ := m₀ σ' h'
    have fx : ∀ a ∈ e.range, σ a = a := fun _ ⟨f, q⟩ => q ▸ h f
    obtain ⟨w456038, w475049⟩ := w339292 l t hV (fun a m => (ar.int _).2 (w642268 _ fx ((ar.int _).1 m)))
      (fun a m => (ar.int _).2 (w642268 _ (fun a m => σ.symm_apply_eq.2 (fx a m).symm) ((ar.int _).1 m))) k
    exact z _ (hc σ σ' _ _ w456038 w475049 (w699173 σ h) m')
  obtain ⟨τ, hτ⟩ := w823946.2.2.1 s'
  obtain ⟨w188269, iso⟩ := (w823946.2.1 p u').1 τ
  obtain ⟨s₂, rfl⟩ : ∃ s₂ : ℂ →+* ℂ, s' = τ.toRingHom.comp s₂ := ⟨τ.symm.toRingHom.comp s', RingHom.ext fun a => by simp⟩
  have f₂ : ∀ a, IsAlgebraic ℚ a → s₂ a = a := fun a h => τ.injective (hτ a h).symm
  have g₂ : w043453 u e w188269 s₂ := fun f => by
    rw [w188269.hW, ← iso.1, ← iso.2, ← u'.hW]; exact g' f
  have w412269 := w288154 w986238 g₂ f₂
  obtain ⟨w₂, p₂, -⟩ := (w823946.2.1 p w188269).2
  obtain ⟨w398963⟩ := w186656 p₂
  haveI := v207062 w₂.V
  obtain ⟨x₂, i₂, q₂⟩ := A.v481252 ha w895915 hb w991681.w074208 c₀ (w068083 w188269) w398963 (((s₂.comp e).comp F).codRestrict w188269.W fun _ => (g₂ _).1)
    fun r d => hF r ((g₂ _).2.1 ((w247127 w188269).1 d))
  obtain ⟨⟨y₂, E₂, o₂⟩, H⟩ := w152994 (p := p) w798515 o₁ ⊤ (fun _ => trivial) (s₂.comp (Subring.subtype _)) (fun a => f₂ a) fun _ => trivial
  obtain ⟨c₂, w010774, hc₂⟩ := H y₂ E₂ o₂
  have pt : w300491 C y₂ fun l => x₂ (f₀ l) := (w724553 o₂).w942729 fun l => congrArg Subtype.val (q₂ l)
  obtain ⟨θ₂, v₂⟩ := X.val (u := w188269) (w412269 _ X.al ▸ (w188269.hj _).1) pt fun l => ((w188269.hW _).1 (x₂ _).2).1
  obtain ⟨ρ₂, r₂, m₂, e₂⟩ := hP w188269 c₂ y₂ θ₂ w010774 v₂
  rw [hq w188269 s₂ x₂ _ g₂ w412269 i₂ ⟨y₂, θ₂, pt, v₂, rfl⟩, sub_self] at e₂
  rw [hS.nat w188269 u' τ.toRingHom ∅ ∅ ρ₂ ρ' iso.1 (fun a => (iso.2 a).2) r₂ r' fun σ₂ h₂ σ' h' k => ?_,
    ← show τ.toRingHom.comp w188269.j = u'.j from RingHom.ext fun b => w245920.A.v488983 w188269 u' τ.toRingHom iso.1 b]
  · exact (hom_eval₂ P w188269.j τ.toRingHom _).symm.trans ((congrArg _ e₂).trans (map_zero _))
  have fx : ∀ f, σ₂ (s₂ (e f)) = s₂ (e f) := fun f => h₂.2.1 _ ((w188269.hW _).1 (g₂ f).1).1
  obtain ⟨σ, hσ⟩ := v105279 s₂ e.range ar.alg σ₂ fun _ ⟨f, q⟩ => q ▸ fx f
  have h : σ ∈ w612381 e := fun f => s₂.injective ((hσ _).trans (fx f))
  obtain ⟨a', m', z⟩ := m₂ σ₂ h₂
  exact (k' σ h σ' h' fun a a' q => k ⟨s₂ a, trivial⟩ ⟨s₂ a', trivial⟩ ((hσ a).symm.trans (congrArg s₂ q))).trans
    (z _ (hc₂ σ σ₂ _ _ (fun _ => Iff.rfl) (fun a a' q => (hσ a).symm.trans (congrArg s₂ q)) (w699173 σ h) m')).symm
omit hp in
theorem v748064 (w895915 : w380013.w557007) (aut : w810138.F.w781405) (fn : w365847) (good : w851932.w101002) (w133875 : w194293) (w823946 : w989905) (w123203 : w479553) (w552997 : w247135)
    (w642907 : w244012) (rep : w007165) (inr : w943086) (w798515 : w568173) (w754151 : w397094) (S : w911996) (env : w380013.w007045 S) : w538605 S := fun D w996693 => by
  obtain ⟨G, c, ζ, al, ev⟩ := env D w996693
  obtain ⟨ad, cn, -⟩ := G.w641148
  have le : D.v804134 D.y₀ ≤ G.𝔱 := sInf_le ad.2
  obtain ⟨k, ⟨-, fd, w209388, rk⟩, -⟩ := (good D (S.C D)).2 D.y₀ ⟨ad.1, Submodule.span_eq_bot.2 fun _ ⟨x, m, x', m', e⟩ =>
    e.trans ((cn x).1 (le m) x' (le m'))⟩
  haveI := G.w672876.2.2.2.fin.2.1
  haveI := adjoin.finiteDimensional al.isIntegral
  obtain ⟨z, w617143, w020316⟩ := w245920.A.v418731 (k ⊔ (G.K₁ ⊔ ℚ⟮ζ⟯))
  refine ⟨c + 2, z, w617143, fun p hp u w w350125 Q y y' θ θ' hc cp hz w857491 hS hQ i i' v v' => ?_⟩
  have hK := fun a (h : a ∈ G.K₁ ⊔ ℚ⟮ζ⟯) => w020316 u.j.fieldRange hz a ((le_sup_right : _ ≤ k ⊔ _) h)
  obtain ⟨e, e1, rfl⟩ := ev p u.v (by omega) cp (by
    obtain ⟨b, rfl⟩ := hK ζ ((le_sup_right : _ ≤ G.K₁ ⊔ _) (mem_adjoin_simple_self ℚ ζ))
    exact w245920.A.v488983 u u u.v.σ.toRingHom (fun a => (u.v.fr a).1) b)
  obtain rfl : w = e.w := by
    have : w.V = e.w.V := ValuationSubring.ext _ _ fun x => (w857491 x).trans (e1 ▸ (e.w285451 x).symm)
    generalize e.w = w' at this
    cases w; cases w'; cases this; rfl
  obtain ⟨α, a1, a2⟩ : ∃ α : ℤ_[p], IsAlgebraic ℚ (u.j α) ∧ ∀ F : Subfield ℂ, u.j α ∈ F → z ∈ F := by
    obtain ⟨b, rfl⟩ := hz
    rcases le_total ‖b‖ 1 with l | l
    · exact ⟨⟨b, l⟩, w617143, fun _ => id⟩
    · exact ⟨⟨b⁻¹, (norm_inv b).trans_le (inv_le_one_of_one_le₀ l)⟩, (map_inv₀ u.j b).symm ▸ w617143.inv,
        fun F h => inv_mem_iff.1 (map_inv₀ u.j b ▸ h)⟩
  have a3 := fun F h a (m : a ∈ k) => w020316 F (a2 F h) a ((le_sup_left : k ≤ _) m)
  obtain ⟨n1, w570428⟩ := inr D (S.C D) p
  obtain ⟨w570428, w074350⟩ := w570428 _ _ ad cn
  obtain ⟨m0, m1⟩ := w754151 D (S.C D) p w350125 hS
  have X : w632472 (S.C D) w350125 Q (u.j α) := ⟨a1, fun F h => a3 F h _ w209388, fun τ y y' v h m => by
    obtain ⟨a, k, -⟩ := (rep D (S.C D) p).1 τ y y' v m
    obtain ⟨i, n⟩ := Function.ne_iff.1 (((S.C D).base 3 three_pos dvd_rfl).1.model.ne _ ad.1)
    have f := a3 (RingHom.eqLocusField τ.toRingHom (RingHom.id ℂ)) h
    obtain ⟨v₀, m₀⟩ := (w300491.v376620 ad.1 n).w538610 (w300491.v376620 ad.1 n) (f _ w209388) fun j => f _ (rk j i)
    exact ⟨a, k, ((rep D (S.C D) p).2.1 τ y y' a k).1.map PadicInt.Coe.ringHom.mapMatrix, w074350 τ v₀ y y' a m₀ k⟩,
    m0, (m1 Q hQ).1, (m1 Q hQ).2.1, (m1 Q hQ).2.2, fun u a => w133875 p u a (by omega)⟩
  have A := w147498 w895915 e fun a ha x => ((w642907 p u _ w857491 _ a.R a.t ⟨a.w589363, a.w619158⟩ (e.w369873.phi _ a ha).1 a.w368920).1 x).imp fun _ => And.right
  obtain ⟨b, hb, g, -, ι, φ, δ, n, w991681, w384715, hk, fx, w875373⟩ := A.ord
  obtain ⟨f, O, V, l, t, ar, w785716, w654577, hV⟩ := w123203 p u
  obtain ⟨q, hq⟩ := A.w317477 w857491 (fun a h => hK a ((le_sup_left : _ ≤ _ ⊔ ℚ⟮ζ⟯) h)) hb w991681 aut w642907 fn X w384715 hk (w570428 δ ⟨hk.2.2.elim fun β h =>
    (rank_of_isUnit δ (IsUnit.of_mul_eq_one β h.2.2.1)).trans (Fintype.card_fin _), rfl, hk.2.1⟩ fx) w875373 w552997 f
  have := fun y θ => A.w754461 w857491 w895915 w823946 w642907 rep w798515 hS (fun γ h => n1 γ h Q hQ) X hb w991681.w074208 ar l w785716 w654577 hV hq (y := y) (θ := θ)
  exact (this y' θ' i' v').trans (this y θ i v).symm

end w581521.w245920.v413950
