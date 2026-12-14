import P.M00447
import P.M94096

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w928675
open Matrix MvPolynomial NumberField w581521.w933418 Subring w128585 w934757
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {p : ℕ} [hp : Fact p.Prime] {v : v921748 p} {𝓗 : Set (w427199 D.n ℚ)}
  {l N e M M' : ℕ} {H : w692049.w555103 s.N l} {R R' U B Z : Type} [CommRing R] [CommRing R'] [CommRing U] [CommRing B] [CommRing Z]
  {δ : W.w704127 v M R} {a : w289150 v C s M} {ι₀ : R →+* a.R} {δ' : W.w704127 v M' R'} {x : a.R →+* v.V} {y : w295602 D.n ℝ}
  {E : Matrix (Fin s.N) (Fin D.n) ℂ} {i : Fin (C.r 3)} {f : Fin (C.r 3) → a.R}

theorem v504839 {k : Type} [Field k] [CharZero k] : IsUnit (p : k) := (Nat.cast_ne_zero.2 hp.out.ne_zero).isUnit
theorem w754871 (h : ∀ r, ¬ (p : a.R) ∣ r → ∃ x y E, a.w662836 x y E ∧ IsUnit (x r)) (k : ℕ) (r)
    (u : ∀ x y E, a.w662836 x y E → (x r : ℂ) / p ^ k ∈ v.V) : (p : a.R) ^ k ∣ r := by
  have p0 : (p : ℂ) ≠ 0 := v504839.ne_zero
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, rfl⟩ : (p : a.R) ∣ r := by_contra fun n => by
      obtain ⟨x, y, E, o, i⟩ := h r n
      rw [show x r = p * (p ^ k * ⟨_, u x y E o⟩) from Subtype.ext (by simp; field_simp; ring)] at i
      exact v.lt.ne ((v.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_left i))
    exact pow_succ' (p : a.R) k ▸ mul_dvd_mul_left _ (ih r fun x y E o => by convert u x y E o using 1; simp; field_simp; ring)
omit hp in
theorem w777308 (b : 𝓞 K) : ((b : K) : ℂ) ∈ v.V :=
  let ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((b.isIntegral_coe.map K.val.toRingHom.toIntAlgHom).tower_top (A := v.V))
  (show w.1 = (b : K) from e) ▸ w.2
theorem w795688 (hs : v753664 a δ ι₀) (o : a.w662836 x y E) : W.w300491 y ((w427383 v (x.comp ι₀)).comp δ.φ) := ((hs.on x y E).1 o).1.v163401 δ.w797567.le
variable (A : W.w706838 H N)
theorem w155604 (hs : v753664 a δ ι₀) (o : a.w662836 x y E) (b : 𝓞 K) : (x (ι₀ (δ.φ (w818866 A _ b))) : ℂ) = (b : K) :=
  (w795688 hs o _).v584265 (A.w289787 (w795688 hs o).v509008 b)
theorem w529992 (hf : ∀ l, f l * ι₀ (δ.φ (w427920 A _ i)) = ι₀ (δ.φ (w427920 A _ l))) : f (W.i δ.j) * ι₀ (δ.φ (w427920 A _ i)) = 1 := by
  rw [hf, w827201, map_one, map_one]
theorem w451401 {b : w289150 v C s 3} {ι : R →+* b.R} {f : Fin (C.r 3) → b.R} (hf : ∀ l, f l * ι (δ.φ (w427920 A _ i)) = ι (δ.φ (w427920 A _ l))) (r : R) :
    w131891 b f (ι r) := fun F _ _ z => by
  set L := Subring.closure (z '' (Set.range f ∪ {c | ∀ i, b.d i c = 0}))
  let k : Subfield F := { (Subalgebra.algebraicClosure L F).toSubring with inv_mem' := fun _ h => IsAlgebraic.inv h }
  have w136914 : ∀ a c, a * c = 1 → z c ∈ k → z a ∈ k := fun a c u w =>
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, u, map_one] : z a * z c = 1) ▸ inv_mem w
  have w331580 : ∀ l, z (f l) ∈ k := fun l => isAlgebraic_algebraMap (⟨_, subset_closure ⟨_, .inl ⟨l, rfl⟩, rfl⟩⟩ : L)
  have m := w613395 A (T := k.toSubring.comap ((z.comp ι).comp δ.φ)) (fun a c u => w136914 _ _ (by rw [← map_mul, ← map_mul, u, map_one, map_one]))
    (fun a => (a.isIntegral.map_of_comp_eq (Int.castRingHom L) (((z.comp ι).comp δ.φ).comp (w818866 A _)) (RingHom.ext_int _ _)).isAlgebraic)
    fun l => show z _ ∈ k from hf l ▸ map_mul z _ _ ▸ mul_mem (w331580 l) (w136914 _ _ (by rw [mul_comm, hf, w827201, map_one, map_one]) (w331580 _))
  have : Algebra.IsAlgebraic L (Subalgebra.algebraicClosure L F) := ⟨fun x => (isAlgebraic_algHom_iff (Subalgebra.val _) Subtype.val_injective).1 x.2⟩
  exact IsIntegral.trans_isAlgebraic L (S := Subalgebra.algebraicClosure L F) (w387317 δ.w779923.1 (z.comp ι) k
    (fun _ => eval₂_mem (s := k.toSubring.comap (z.comp ι)) (fun _ _ => intCast_mem _ _) fun _ => m _) r)
variable (V : W.w022746 N v) (sat : w404137) (hs : v753664 a δ ι₀)
include V sat hs
theorem w029507 {b : 𝓞 K} (h : v.V.valuation (b : K) = 1) : IsUnit (ι₀ (δ.φ (w818866 A _ b))) := by
  have := a.w619158
  have n : ((b : K) : ℂ) ≠ 0 := fun e => by simp [e] at h
  obtain ⟨z, u⟩ := V.pr.2.2.2 _ (inv_mem (b : K).2) ((v.V.valuation_le_one_iff _).1 (by simp [h]))
  refine isUnit_of_mul_isUnit_left (y := z) (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (IsAdicComplete.le_jacobson_bot
    (Ideal.span {(p : a.R)}) (Ideal.mem_span_singleton.2 (pow_one (p : a.R) ▸ w754871 (sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs).1 1 _
      fun x y E o => ?_))))
  convert neg_mem (mul_mem (w777308 b) u) using 1
  simp [-RingHom.coe_comp, w155604 A hs o]; field_simp; ring
theorem w542715 {b : 𝓞 K} {z : ℤ} {k : ℕ} (u : (((b : K) : ℂ) - z) / p ^ k ∈ v.V) (ξ : a.R →+* Z) :
    (p : Z) ^ k ∣ ξ (ι₀ (δ.φ (w818866 A _ b))) - z := by
  simpa using map_dvd ξ (w754871 (sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs).1 k (ι₀ (δ.φ (w818866 A _ b)) - z) fun x y E o => by
    simpa [-RingHom.coe_comp, w155604 A hs o] using u)
omit V sat hs

variable [Algebra B U] [IsLocalization.Away (p : B) U] {Q : Subring (𝓗 → W.F)} {μ : ↥(W.S δ.j ⊔ w220534 W.F (w332507 v)) →+* Q} {G : Fin (C.r 3) → Q}
  {ι : a.R →+* B} {η : Q →+* U} {g : Fin (C.r 3) → B} {w : U}
omit hp in
variable (U) in
theorem w384715 (x : B →+* Z) (u : IsUnit (p : Z)) : ∃ z : U →+* Z, ∀ b, z (algebraMap B U b) = x b :=
  ⟨_, IsLocalization.Away.lift_eq (p : B) (map_natCast x p ▸ u)⟩
variable (ι η) in
def w662836 (x : B →+* v.V) (y : w295602 D.n ℝ) (β : w427199 D.n ℚ) : Prop := (∃ E, a.w662836 (x.comp ι) y E) ∧ ∃ (h : β ∈ 𝓗) (z : U →+* ℂ),
  (∀ b, z (algebraMap B U b) = x b) ∧ ∀ q : Q, W.w820043 y (q.1 ⟨β, h⟩) (z (η q))
variable (T : w065508 Q μ G) (sq : ∀ r, η (μ (inclusion le_sup_left r)) = algebraMap B U (ι (ι₀ (δ.φ r))))
  (hg : ∀ l, algebraMap B U (g l) = w * η (G l))
include T sq hg
theorem w545177 {Y o m e₀} (w265582 : W.w528174 (T := Y) o m e₀) (hf : ∀ l, f l * ι₀ (δ.φ (w427920 A _ i)) = ι₀ (δ.φ (w427920 A _ l))) :
    w296146 a ι (w662836 ι η) g o m e₀ f := by
  rintro x y β I τ ϑ ⟨-, b, z, hz, ev⟩ w130284 cc h j l
  obtain ⟨τ', t1, t2⟩ := w265582 y τ w130284.2.2.1
  have := NoZeroDivisors.to_isDomain (v169275.v071449 Y ℂ)
  obtain ⟨z0, w823203⟩ := t2 _ (A.w889826 (j := δ.j) (ev 1).1 fun r u => (T.mu (inclusion le_sup_left ⟨r, u⟩) _ ▸ ev _ :).v509008)
  obtain ⟨θ, k⟩ := w384715 U ϑ (map_natCast (algebraMap ℂ (v169275.v071449 Y ℂ)) p ▸ v504839.map _)
  let χ : Q →+* W.L (o.pr y) := ((Pi.evalRingHom _ (⟨_, b⟩ : 𝓗)).comp Q.subtype).codRestrict _ fun q => (ev q).v509008
  have c : ∀ q, MvPowerSeries.constantCoeff (θ.comp η q) = MvPowerSeries.constantCoeff (τ'.comp χ q) := fun q =>
    (RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (p : B)) (j := MvPowerSeries.constantCoeff.comp θ) (k := z)
      (RingHom.ext fun r => ((congrArg _ (k r)).trans (cc r)).trans (hz r).symm)) _).trans ((t1 _).trans (ev q).2.2).symm
  have al : ∀ r O, r.1 ∈ w220534 W.F O → (θ.comp η).comp μ r = (τ'.comp χ).comp μ r := fun r O u => w517037 (ε := MvPowerSeries.constantCoeff)
    (fun _ => rfl) (w617864 u) (c _)
  have key := RingHom.congr_fun (v974137.T.w330748 T.w368920.1 _ (RingHom.ker_ne_top MvPowerSeries.constantCoeff) (θ.comp η) (τ'.comp χ)
    (w645784 (w887352 A (fun r => al _ _ (A.w751288 ⊤ r)) fun l => mul_right_cancel₀ (b := τ (m.z (e₀ (W.i δ.j))))
      (fun e => z0 ((w130284.2.2.1 _).symm.trans (e ▸ map_zero _))) ?_) (RingHom.ext fun r => al _ _ r.2))
    fun q => (RingHom.sub_mem_ker_iff _).2 (c q))
  · rw [← k, ← k, hg, hg, map_mul, map_mul, ← w823203 β l (χ (G l)) (T.g l _), ← w823203 β j (χ (G j)) (T.g j _), show θ (η (G j)) = τ' _ from key _,
      show θ (η (G l)) = τ' _ from key _]
    ring
  refine Eq.trans ?_ (w823203 1 l _ ((T.mu _ _).trans (by rw [map_one]; rfl))).symm
  rw [show ((θ.comp η).comp μ).comp _ _ = _ from (congrArg θ (sq _)).trans (k _), ← hf, map_mul, map_mul, mul_right_comm, h, mul_right_comm,
    ← map_mul, ← map_mul, w529992 A hf]
  simp
variable (t : Stab v C e 𝓗) (w413722 : IsUnit w)
include V sat hs t w413722
include A in
theorem w785549 (w528532 : w306797) (k : Type) [Field k] [CharZero k] (O : ValuationSubring k) (x : B →+* O) :
    ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x (g l) ≠ 0 ∧ ∀ l', x (g l) ∣ x (g l') := by
  obtain ⟨z, hz⟩ := w384715 (p := p) U (O.subtype.comp x) v504839
  obtain ⟨β, b⟩ := T.pr _ (RingHom.ker_isPrime (z.comp η))
  let pr := ((Pi.evalRingHom _ β).comp Q.subtype).rangeRestrict
  obtain ⟨ζ, k⟩ : ∃ ζ : _ →+* k, ∀ q, ζ (pr q) = z (η q) := ⟨pr.liftOfSurjective (RingHom.rangeRestrict_surjective _)
    ⟨z.comp η, fun q u => b q (congrArg Subtype.val u)⟩, RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  have r : ∀ c (r : W.S δ.j), c.1 = r.1 → ζ c = x (ι (ι₀ (δ.φ r))) := fun c r u => (congrArg ζ (show c = pr (μ (inclusion le_sup_left r)) from
    Subtype.ext (u.trans (T.mu (inclusion le_sup_left r) β).symm))).trans ((k _).trans ((congrArg z (sq r)).trans (hz _)))
  obtain ⟨S, m, h⟩ := w528532 _ _ _ _ W _ H N A p v V δ.j _ β _ (pr ∘ G) _ (t _ β.2).1 (fun c u => ⟨_, T.mu (inclusion le_sup_left ⟨c, u⟩) β⟩)
    (fun l => (T.g l β).trans (div_eq_inv_mul _ _)) _ O ζ (fun c u => r c ⟨_, u⟩ rfl ▸ Subtype.prop _)
    (fun c b u n => r c (w818866 A _ b) u ▸ (O.valuation_eq_one_iff _).1 (((w029507 A V sat hs n).map ι).map x)) (by_contra fun n =>
      RingHom.ker_ne_top (ζ.comp pr) (top_le_iff.1 (T.sp.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun l => by_contra fun u => n ⟨l, u⟩)))))
  have e : ∀ l, (x (g l) : _) = z w * ζ ((pr ∘ G) l) := fun l => (hz _).symm.trans (by rw [hg, map_mul, ← k]; rfl)
  refine ⟨S, m, fun l u => ⟨fun n => mul_ne_zero (w413722.map z).ne_zero (h l u).1 ((e l).symm.trans (congrArg _ n)),
    fun l' => ⟨⟨_, (h l u).2 l'⟩, Subtype.ext ((e l').trans (Eq.trans ?_ (congrArg (· * _) (e l).symm)))⟩⟩⟩
  rw [mul_assoc, mul_div_cancel₀ _ (h l u).1]
theorem w040962 (w453864 : w340091) {δ' : W.w704127 v 3 R'} {b : w289150 v C s 3} {ι₁ : R' →+* b.R} (hb : v753664 b δ' ι₁) {f : Fin (C.r 3) → b.R}
    (hf : ∀ l, f l * ι₁ (δ'.φ (w427920 A _ i)) = ι₁ (δ'.φ (w427920 A _ l))) : w803681 a b ι (w662836 ι η) g i f := by
  obtain ⟨Y, _, lam, φ', d, c, h⟩ := w626589 (j' := δ'.j) A t T
  obtain ⟨Z, _, i₁, i₂, -, top, -, -, un, -⟩ := w453864 ℤ U R' (Int.castRingHom U) (Int.castRingHom R')
  obtain ⟨m, hm⟩ := h.ext Z (i₁.comp η) (i₂.comp δ'.φ)
  obtain ⟨n, u, o, eq⟩ := w668941 top (δ'.g.map i₂ * m * δ.g⁻¹.map (((i₁.comp (algebraMap B U)).comp ι).comp ι₀))
  obtain ⟨⟨_, k, rfl⟩, hu⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers (p : B)) u
  choose u' hu using hu
  replace hu : ∀ i, algebraMap B U (u' i) = p ^ k * u i := fun i => (hu i).trans (by simp [Algebra.smul_def])
  have core : ∀ (S : Type) [CommRing S] (x : B →+* S) (z : U →+* S) (ψ : R' →+* S), (∀ b, z (algebraMap B U b) = x b) →
      (∀ l, z (η (G l)) = z (η (G (W.i δ'.j))) * ψ (δ'.φ (w427920 A _ l))) → (∀ c, x (ι (ι₀ (δ.φ (w818866 A _ c)))) = ψ (δ'.φ (w818866 A _ c))) →
      ∃ β : Y →+* S, β.comp lam = z.comp η ∧ β.comp φ' = ψ.comp δ'.φ ∧ ∑ i, x (u' i) • (o i).map ψ =
        (p : S) ^ k • (δ'.g.map ψ * c.map β * (δ.g.map ((x.comp ι).comp ι₀))⁻¹) := fun S _ x z ψ hz h1 h2 => by
    obtain ⟨Λ, rfl, rfl⟩ := un S z ψ (RingHom.ext_int _ _)
    obtain rfl : (Λ.comp i₁).comp (algebraMap B U) = x := RingHom.ext hz
    obtain ⟨β, w747348, w583709, w462446⟩ := hm _ Λ h1 fun c => (congrArg (Λ.comp i₁) (sq _)).trans (h2 c)
    refine ⟨β, w747348, w583709, ?_⟩
    have := congrArg (·.map Λ) eq
    simp only [Matrix.map_mul] at this
    rw [w462446, ← w769529 _ δ.iso.1.1]
    exact Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply, hu, Finset.mul_sum, mul_assoc]) (congrArg _ this.symm)
  refine ⟨k, n, u', fun i => (o i).map ι₁, ⟨fun _ _ _ => w451401 A hf _, fun j => (hb.t j).1 ▸ w451401 A hf _⟩, ?_, ?_⟩
  · rintro x ψ y β E E' ⟨-, hβ, z, hz, ev⟩ on w937026
    have p1 := w795688 hs on
    have p2 := w795688 hb w937026
    obtain ⟨c₀, c1, c2⟩ := (A.hk _ _ _ _ (t _ hβ).1).2 y p1.v509008 p1.le p2.le
    obtain ⟨γ, w747348, -, w462446⟩ := core ℂ (w427383 v x) z (w427383 v (ψ.comp ι₁)) hz (fun l => (ev _).v584265 (w599162 (j' := δ'.j) A t T ⟨β, hβ⟩ l ▸
      (ev _).mul ((A.pull _ _ (t _ hβ).1 y p1.v509008 _ _).2 (p2 _)))) fun c => (w155604 A hs on c).trans (w155604 A hb w937026 c).symm
    obtain rfl : c.map γ = c₀ := Matrix.ext fun a b => h.ev y ⟨β, hβ⟩ γ a b _ (fun q => (RingHom.congr_fun w747348 q : γ _ = z _) ▸ ev q) (c1 a b)
    rw [show Matrix.map _ (fun z : v.V => (z : ℂ)) = _ from Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply]) w462446,
      ((hs.on _ _ _).1 on).2, ((hb.on _ _ _).1 w937026).2, Matrix.mul_assoc, c2, Matrix.smul_mul, Matrix.mul_assoc (_ * _), Matrix.mul_assoc]
    congr 3
    exact (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (w884072 δ.iso.1 (w427383 v ((x.comp ι).comp ι₀))).1)).symm
  rintro S _ x ψ w510753 hh hx _ rfl
  let F := algebraMap S (Localization.Away (p : S))
  obtain ⟨z, hz⟩ := w384715 U (F.comp x) (map_natCast F p ▸ IsLocalization.Away.algebraMap_isUnit _)
  have g1 : ∀ l, z (η (G l)) = z (η (G i)) * F.comp ψ (f l) := fun l => (w413722.map z).mul_left_cancel (by
    rw [← mul_assoc, ← map_mul, ← map_mul, ← hg, ← hg, hz, hz]; exact (congrArg F (hx l)).trans (map_mul F _ _))
  obtain ⟨γ, w747348, w583709, w462446⟩ := core _ _ z ((F.comp ψ).comp ι₁) hz (fun l => by
      rw [g1 l, g1 (W.i _), RingHom.comp_apply _ ι₁, ← hf, mul_assoc, ← map_mul, mul_left_comm, w529992 A hf, mul_one])
    fun c => congrArg F (sub_eq_zero.1 (v750018 hh fun k => let ⟨z, u⟩ := v162668 hp.out.ne_zero V.pr.2.2.2 (c : K).2 (w777308 c) k
      sub_sub_sub_cancel_right _ _ (z : S) ▸ dvd_sub (w542715 A V sat hs u (x.comp ι)) (w542715 A V sat hb u ψ)))
  have w277002 : γ.comp (lam.comp (μ.comp (inclusion le_sup_left))) = (((F.comp x).comp ι).comp ι₀).comp δ.φ := RingHom.ext fun r =>
    (RingHom.congr_fun w747348 _).trans ((congrArg z (sq r)).trans (hz _))
  obtain ⟨m1, w066881, w894543⟩ := w704916.P.w983160 s _ _ _ _ _ _ _ _ d c γ _ _ (w805030 (A.w368920 _).2.2.1 (γ.comp φ')) h.mor (w277002 ▸ w884072 δ.iso.1 _)
    (w583709 ▸ w884072 δ'.iso.1 _)
  obtain ⟨w456038, w475049, w303567⟩ := v037707 (f := F) (c := ∑ i, x (u' i) • ((o i).map ι₁).map ψ) (k := (p : S) ^ k) (IsLocalization.injective _
    (Submonoid.powers_le.2 w510753.mem_nonZeroDivisors)) (Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply])
      (w462446.trans (by rw [map_pow, map_natCast])))
  refine ⟨w456038 m1, w475049 w066881, fun d₀ => ?_⟩
  obtain ⟨d', r⟩ := w986721 (R := Localization.Away (p : S)) d₀ p
  refine w303567 d₀ d' _ _ r (by simp) ?_
  convert w894543 d' _ _ (w277002 ▸ w639645 δ.w779923.1 hs.t a.dt _ d') (w583709 ▸ w639645 δ'.w779923.1 hb.t b.dt _ d') fun q => sub_eq_zero.1
    (h.w107538 _ _ _ (w444036 d' γ (.id _) _ d) (fun j => ?_) q) using 3
  · congr 1; ext; simp [F, r, Algebra.smul_def]
  · ext; simp [F, r, Algebra.smul_def]
  have := fun i => (h.mor.ext i).1 ((W.P δ.j).t j)
  simp only [RingHom.comp_apply, ((A.w368920 _).2.1.dt _ _).1] at this
  simp [this, apply_ite]
omit T sq hg V hs t w413722 hp
theorem w421463 (w777486 : w062823) (w754151 : w397094) (reg : w672629) (w043961 : w749992) (w453864 : w340091) (w994260 : w205751) (pt : v441779) (w619158 : w942839) (w465250 : w539235) (w528532 : w306797) : w182288 := by
  refine fun D C s K W l H N A p hp v V Y o m e₀ w265582 => ⟨W.k, fun M e 𝓗 t a ⟨R, _, δ, ι₀, hs⟩ i f cf => ?_⟩
  obtain ⟨Q, μ, G, T⟩ := w150603 (j := δ.j) A t V w777486 w754151 reg w043961 w453864 w994260 pt
  obtain ⟨-, -, w624511, κ, w886459, w407511⟩ := sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs
  have hf := (w624511 (w427920 A _) fun _ => rfl).2 i f cf
  obtain ⟨U, _, ρ, η, sq, top, u1, w780697, un, -⟩ := w453864 _ _ _ κ μ
  obtain ⟨-, _, w723868, ⟨ε, w221971, -⟩, -⟩ := (w619158 p _ R _ hp.out δ.w779923).2 _ ι₀ hs.cp
  obtain ⟨B, ι, w747348, w583709, w462446, w810668, _⟩ := w465250 p a.R U ρ a.w589363 (have := δ.w779923.2.2; (RingEquiv.ofBijective _ w723868).symm.toMulEquiv.isDomain _)
    (letI := ε.toAlgebra; haveI : Algebra.FiniteType _ _ := w849877 w221971; Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin s.m) (ZMod p)) _)
    (u1 T.w368920.1) (w780697 T.w368920.2)
  replace w747348 : ∀ r, algebraMap B U (ι r) = ρ (algebraMap _ _ r) := RingHom.congr_fun w747348
  have sq' : ∀ r, η (μ (inclusion le_sup_left r)) = algebraMap B U (ι (ι₀ (δ.φ r))) := fun r =>
    (RingHom.congr_fun sq _).symm.trans ((congrArg ρ (RingHom.congr_fun w886459 r)).trans (w747348 _).symm)
  obtain ⟨⟨_, k, rfl⟩, hg⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers (p : B)) fun l => ι (f (W.i δ.j)) • η (G l)
  choose g hg using hg
  replace hg : ∀ l, algebraMap B U (g l) = algebraMap B U (p ^ k * ι (f (W.i δ.j))) * η (G l) := fun l =>
    (hg l).trans ((smul_smul _ _ _).trans (Algebra.smul_def _ _))
  have w821791 := IsLocalization.Away.algebraMap_isUnit (S := U) (p : B)
  have w413722 : IsUnit (algebraMap B U (p ^ k * ι (f (W.i δ.j)))) := by
    rw [map_mul, map_pow]; exact (w821791.pow k).mul (((IsUnit.of_mul_eq_one _ (w529992 A hf)).map ι).map _)
  refine ⟨B, _, ι, w662836 ι η, k, g, ⟨w583709, isRegular_iff_mem_nonZeroDivisors.2 (mem_nonZeroDivisors_iff_right.2 fun r u =>
    Subtype.ext (w821791.mul_left_eq_zero.1 (congrArg Subtype.val u))), w462446, w810668, fun x y E on β hβ => ?_, fun x y E on => ?_, ?_,
    w785549 A V sat hs T sq' hg t w413722 w528532⟩, w545177 A T sq' hg w265582 hf, fun b ⟨R', _, δ', ι₁, hb⟩ i' f' cf' => w040962 A V sat hs T sq' hg t w413722 w453864 hb
      (((sat _ _ _ _ W _ H N A p v V 3 R' δ' b ι₁ hb).2.2.1 (w427920 A _) fun _ => rfl).2 i' f' cf')⟩
  · have p1 := w795688 hs on
    obtain ⟨z₀, h0⟩ := w384715 (p := p) (Localization.Away (p : a.R)) (w427383 v x) v504839
    have p2 := w407511 x y E z₀ on (RingHom.ext h0)
    let χ : Q →+* W.L y := ((Pi.evalRingHom _ (⟨_, hβ⟩ : 𝓗)).comp Q.subtype).codRestrict _ fun q => (T.pt y p1.v509008 p1.le).1 q _
    obtain ⟨z, w617143, w020316⟩ := un _ z₀ ((W.ev y).comp χ) (RingHom.ext fun r => (p2 r).v584265
      ((congrArg (W.w820043 y · _) (T.mu r ⟨_, hβ⟩)).mp (w464624 p1.v509008 (χ (μ r)))))
    have w209388 : ∀ r, z (algebraMap B U (ι r)) = x r := fun r => (congrArg z (w747348 r)).trans ((RingHom.congr_fun w617143 _).trans (h0 r))
    have w136914 : ∀ b, z.comp (algebraMap B U) b ∈ v.V := fun b => by
      letI := ι.toAlgebra
      obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq x (z.comp (algebraMap B U)) (RingHom.ext w209388).symm
        (w583709.to_isIntegral b))
      exact e ▸ w.2
    have e : (RingHom.codRestrict _ _ w136914).comp ι = x := RingHom.ext fun r => Subtype.ext (w209388 r)
    have ev : ∀ q : Q, W.w820043 y (q.1 ⟨β, hβ⟩) (z (η q)) := fun q => ⟨p1.v509008, _, (RingHom.congr_fun w020316 q).symm⟩
    refine ⟨_, ⟨e, ⟨E, e.symm ▸ on⟩, hβ, z, fun _ => rfl, ev⟩, fun x' ⟨e', _, _, z', h', w521630⟩ => RingHom.ext fun b => Subtype.ext
      ((h' b).symm.trans (top.ge.trans (sup_le (c := z'.eqLocus z) ?_ ?_) trivial))⟩
    · rintro _ ⟨r, rfl⟩
      exact RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (p : a.R)) (j := z'.comp ρ) (k := z.comp ρ) (RingHom.ext fun r =>
        ((congrArg z' (w747348 r)).symm.trans ((h' _).trans (congrArg _ (RingHom.congr_fun e' r)))).trans ((w209388 r).symm.trans (congrArg z (w747348 r))))) r
    rintro _ ⟨q, rfl⟩
    exact (w521630 q).v584265 (ev q)
  · have p1 := w795688 hs on
    obtain ⟨z, hz⟩ := w384715 (p := p) U (w427383 v x) v504839
    obtain ⟨β, h⟩ := (T.pt y p1.v509008 p1.le).2 (z.comp η) (by
      rw [RingHom.comp_assoc, ← sq]; exact w407511 _ y E (z.comp ρ) on (RingHom.ext fun r => (congrArg z (w747348 r)).symm.trans (hz _)))
    refine ⟨β, β.2, fun β' => ⟨fun ⟨_, b, z', h', ev⟩ => (h ⟨β', b⟩).1 ?_, fun ⟨γ, c, e⟩ =>
      ⟨⟨E, on⟩, e ▸ w708060 A t β c, z, hz, (h ⟨β', _⟩).2 ⟨γ, c, e⟩⟩⟩⟩
    rwa [IsLocalization.ringHom_ext (.powers (p : B)) (j := z) (k := z') (RingHom.ext fun r => (hz r).trans (h' r).symm)]
  rintro x y β ⟨⟨E, on⟩, hβ, z, hz, ev⟩ l
  have p1 := w795688 hs on
  have n := A.w889826 p1.v509008 p1.le
  obtain ⟨w271445, v1⟩ := (A.val _ _ (t _ hβ).1 (W.i δ.j) l).2 y p1.v509008
  obtain ⟨⟨-, n', -⟩, v2⟩ := cf _ y E on
  rw [← hz, hg, map_mul, hz, (ev _).v584265 (T.g l ⟨β, hβ⟩ ▸ (v1 n).1 :), map_mul, MulMemClass.coe_mul, show (x (ι _) : ℂ) = _ from v2 _]
  simp; field_simp

end w581521.w167885.w928675
