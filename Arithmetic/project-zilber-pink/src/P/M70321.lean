import P.M58395
import P.M99276
import P.M48009

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w358809
open NumberField w581521.w933418 w128585 w864864 Subring w581521.v974137.T IsLocalRing

theorem w865992 {K : Type} [Field K] [NumberField K] (U : ValuationSubring K) (h : U ≠ ⊤) {x : K} (m : x ∈ U) :
    ∃ a s : 𝓞 K, (s : K) ≠ 0 ∧ (s : K)⁻¹ ∈ U ∧ x = a / s := by
  set f : 𝓞 K →+* U := (algebraMap _ K).codRestrict U.toSubring fun a => w090660 (R := ℤ) a.2 U fun n => by simp
  have w269440 : ∀ s, s ∉ (maximalIdeal U).comap f → (algebraMap _ K s)⁻¹ ∈ U := fun s hs => (U.valuation_le_one_iff _).mp (by
    rw [map_inv₀, show U.valuation (algebraMap _ K s) = 1 from (U.valuation_eq_one_iff (f s)).mp (of_not_not hs), inv_one])
  have ne : (maximalIdeal U).comap f ≠ ⊥ := fun e => h <| eq_top_iff.mpr fun x _ => by
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
    rw [div_eq_mul_inv]; exact mul_mem (f a).2 (w269440 s fun m => nonZeroDivisors.ne_zero hs (e.le m))
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨_, inferInstance, ne⟩
  obtain ⟨a, s, hs, rfl⟩ := (ValuationSubring.eq_of_le_of_ne_top (P.valuationSubringAtPrime K)
    (by rintro x ⟨a, s, hs, rfl⟩; exact mul_mem (f a).2 (w269440 s hs)) h).ge m
  exact ⟨a, s, fun e => hs (by rw [show s = 0 from Subtype.ext e]; exact zero_mem _), w269440 s hs, (div_eq_mul_inv _ _).symm⟩
theorem w766462 {O A : Type} (K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    [Algebra K ℂ] (V : ValuationSubring ℂ) [CommRing A] [IsDomain A] [Algebra O A] [Algebra.FiniteType O A] {g : O →+* ℂ}
    (j : Function.Injective g) (u : ∀ a, g a ∈ V) (w : ∀ a ∈ maximalIdeal O, V.valuation (g a) < 1) (i : Function.Injective (algebraMap O A))
    {I : Ideal A} (n : I ≠ ⊤) : ∃ x : A →+* ℂ, (∀ a ∈ I, x a = 0) ∨
      (∀ o, x (algebraMap O A o) = g o) ∧ ∀ a, x a ∈ V ∧ (a ∈ I → V.valuation (x a) < 1) := by
  obtain ⟨m, hm, l⟩ := I.exists_le_maximal n
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  by_cases c : algebraMap O A π ∈ m
  · let _ := g.toAlgebra
    have : FaithfulSMul O ℂ := (faithfulSMul_iff_algebraMap_injective ..).mpr j
    obtain ⟨x, -, hx⟩ := v974137.T.lift V u w hπ m c ⊥ bot_le fun h => hπ.ne_zero (i (h.trans (map_zero _).symm))
    exact ⟨x, .inr ⟨x.commutes, fun a => ⟨(hx a).1, fun h => (hx a).2.2.2 (l h)⟩⟩⟩
  obtain ⟨x, h⟩ := w155892 (O := O) K m fun o h => by_contra fun z => by
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible z hπ
    rw [map_mul, map_pow, Ideal.unit_mul_mem_iff_mem _ (u.isUnit.map _)] at h
    exact c (hm.isPrime.mem_of_pow_mem _ h)
  exact ⟨x, .inl fun a u => h a (l u)⟩

variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {y : w295602 D.n ℝ} {S S' T : Subring W.F} {O O' : Subring ℂ}
  {L M M' d l N : ℕ} {α : w427199 D.n ℚ} {i i' : Fin (C.r 3)} {H : w692049.w555103 s.N l}
theorem w901990 (o : W.v522024 O M i S) : ∃ h, ∃ m : h ∈ W.w473227 (W.Z ⊤ i), h ∈ W.v080436 M ∧ h ≠ 0 ∧ h⁻¹ ∈ W.w473227 (S ⊔ w220534 W.F ⊤) ∧ S ≤ w661122 _ h m := by
  obtain ⟨-, -, h, a, b, c, e⟩ := o
  obtain ⟨n, u⟩ := e 1 (one_mem _)
  exact ⟨h, w768119 (w321681 le_top) (IsIntegral.of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ u)), a, b,
    w768119 (sup_le_sup_left (w658033 le_top) _) c, fun x m => let ⟨n, u⟩ := e x m; ⟨_, w768119 (w321681 le_top) u⟩⟩
theorem w313989 (h : w220534 W.F O ≤ T) : w220534 W.F O ≤ T.comap (W.π α : W.F →+* W.F) :=
  w647731 fun c m => h (((W.π α).commutes c).symm ▸ w320738 m :)
variable (A : W.w706838 H N)
include A
theorem w927693 (k : w940399 D D d α) (o : W.v522024 O M i S) (o' : W.v522024 O' M' i' S') (n : W.ζ 1 i ≠ 0) (n' : W.ζ 1 i' ≠ 0) (f' : ∀ l, W.f i' l ∈ S')
    (hL : w143928 L) (e : M ∣ L) (e' : M' * d ^ 2 ∣ L) (r : S ≤ T) (r' : W.pS α S' ≤ T) (v : T ≤ W.v080436 L)
    (w : T ≤ W.w473227 (S ⊔ W.pS α S' ⊔ w220534 W.F ⊤)) : W.v522024 ⊤ L i T := by
  obtain ⟨h, m, hl, h0, hi, ha⟩ := w901990 o
  obtain ⟨g, m', w733344, w586492, gi, ga⟩ := w901990 o'
  have z := A.w409804 k n'
  have w322938 := div_ne_zero z n
  have w914655 := (A.val d α k i i').1
  have w705293 := w086218 ((mul_dvd_mul_right o'.1.2 _).trans e') (A.w268876 k i i')
  have w603763 : ∀ a ∈ W.w473227 (S' ⊔ w220534 W.F ⊤), W.π α a ∈ W.w473227 (T ⊔ w220534 W.F ⊤) := fun a => w549229 (W.π α : W.F →+* W.F) fun _ t => w708049
    (sup_le (map_le_iff_le_comap.1 (r'.trans le_sup_left)) (w313989 le_sup_right) t)
  have w270097 := w603763 _ (w768119 (w319990 le_sup_right fun l => le_sup_left (a := S') (f' l)) (A.val d _ (w991288 k) i' i).1)
  rw [(A.w692588 d α d _ k (w991288 k)).1, w840396 k, ← inv_div] at w270097
  have w044465 : ∀ a ∈ W.w473227 (W.Z ⊤ i'), W.π α a ∈ w661122 _ _ w914655 := fun a u => w137668 w914655 le_rfl (w549229 (W.π α : W.F →+* W.F) (fun _ t => w708049
    (w319990 (w313989 ((le_sup_left.trans w708049).trans (w151181 w914655))) (fun l => ⟨1, by
      convert (A.val d α k i l).1 using 1
      rw [RingHom.coe_coe, A.w254677 k]; field_simp⟩) t)) u)
  generalize W.ζ α i' / W.ζ 1 i = ω at *
  obtain ⟨t, w656176⟩ := w044465 g m'
  have w400965 : W.π α g ≠ 0 := (map_ne_zero _).2 w586492
  have w954675 := mul_mem m (mul_mem w914655 w656176)
  have w136914 : ∀ x, x ≠ 0 → ∀ b ∈ W.w473227 (W.Z ⊤ i), h * (ω * (ω ^ t * W.π α g)) = b * x → x⁻¹ ∈ w661122 _ _ w954675 := fun x x0 b u q =>
    ⟨1, by rwa [pow_one, q, mul_inv_cancel_right₀ x0]⟩
  refine ⟨hL, v, _, mul_mem (w086218 e hl) (mul_mem w705293 (mul_mem (pow_mem w705293 t) (w086218 e' (A.w470172 k w733344)))), by simp [*], ?_, fun a u => ?_⟩
  · rw [mul_inv, mul_inv, mul_inv, ← inv_pow, ← map_inv₀]
    exact mul_mem (w768119 (sup_le_sup_right r _) hi) (mul_mem w270097 (mul_mem (pow_mem w270097 t) (w603763 _ gi)))
  obtain ⟨q, u⟩ := w137668 w954675 (sup_le (sup_le (ha.trans (w141192 m h0 (w151181 w954675) (w136914 h h0 _ (mul_mem w914655 w656176) (mul_comm _ _)))) (by
    rintro _ ⟨b, u, rfl⟩
    obtain ⟨q, u⟩ := ga u
    convert mul_mem (pow_mem (w136914 _ w400965 _ (mul_mem m (mul_mem w914655 (pow_mem w914655 t))) (by ring)) q)
      (w141192 w914655 w322938 (w151181 w954675) (w136914 ω w322938 _ (mul_mem m w656176) (by ring)) (w044465 _ u)) using 1
    rw [map_mul, map_pow, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ w400965), RingHom.coe_coe]))
    ((le_sup_left.trans w708049).trans (w151181 w954675))) (w u)
  exact ⟨q, by rw [pow_succ', mul_assoc]; exact mul_mem w954675 u⟩
theorem w466273 (m : y ∈ D.X) (n : W.ζ 1 i ≠ 0) (h : ∀ l, W.f i l ∈ W.L y) : C.θ 3 y i ≠ 0 := fun e => by
  obtain ⟨j, z⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  exact (A.w674406 m z i).v164908 (div_ne_zero n ((A.reg y m j).1 z).1) (by rw [w128585.f, inv_div]; exact h j) (by rw [e, zero_div])
omit A

theorem w528532 (pt : v441779) (w754151 : w397094) : w306797 := fun D C s K W _ H N A p _ v P j d α Q G w k le hG F _ O z w998085 w382939 ⟨l₁, n₁⟩ => by
  have := Nonempty.intro l₁
  obtain ⟨l₀, w382937⟩ := Finite.exists_max fun l => O.valuation (z (G l))
  have n₀ : z (G l₀) ≠ 0 := fun e => n₁ (by simpa [e] using w382937 l₁)
  have i0 : ∀ l, O.valuation (z (G l) / z (G l₀)) ≤ 1 := fun l => by rw [map_div₀]; exact div_le_one_of_le₀ (w382937 l) zero_le
  suffices h : ∃ T ∈ C.𝒯 3, ∀ l ∈ T, ¬ O.valuation (z (G l) / z (G l₀)) < 1 from h.imp fun T h => ⟨h.1, fun l m =>
    have e := (i0 l).eq_of_not_lt (h.2 l m)
    ⟨fun u => by simp [u] at e, fun l' => (O.valuation_le_one_iff _).1 (by
      rw [← div_div_div_cancel_right₀ n₀, map_div₀, e, div_one]; exact i0 l')⟩⟩
  obtain ⟨Q', z', hz⟩ := w881948 z
  have mem : ∀ b c : Q, z c ≠ 0 → z b / z c ∈ O → b.1 / c.1 ∈ (O.toSubring.comap z').map Q'.subtype := fun b c n u =>
    let ⟨h, e⟩ := hz b c n; ⟨⟨_, h⟩, mem_comap.2 (e ▸ u), rfl⟩
  have := A.fin.1
  have : NumberField K := {}
  let q : K →+* w340002 := (algebraMap K ℂ).codRestrict w340002 fun a => mem_algebraicClosure_iff.2 (w135790 A a.2)
  let κ := (algebraMap w340002 W.F).comp q
  have hκ : ∀ a : 𝓞 K, κ a = W.κ a := fun a => (A.fin.2.2.2 a _ rfl).symm
  let U := v.V.comap (algebraMap K ℂ)
  have iU : ∀ a : 𝓞 K, (a : K) ∈ U := fun a => w090660 (R := ℤ) a.2 U fun n => by simp
  have w535036 : U ≠ ⊤ := fun e => (U.mem_nonunits_iff_or.mp ((w075560 v.V _ (p : K)).mpr (by simpa using v.lt))).elim
    (Nat.cast_ne_zero.mpr P.pr.1.ne_zero) (· (e.ge trivial))
  have := w630540 U w535036
  let _ : Algebra U W.F := (κ.comp U.subtype).toAlgebra
  let E : Option (_ ⊕ _) → W.F := fun o => o.elim (W.h (W.i j) j 1)⁻¹ (Sum.elim (W.f (W.i j)) fun l => W.π α (W.f l₀ l))
  let B := Algebra.adjoin U (Set.range E)
  have : Algebra.FiniteType U B := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range E, rfl⟩)
  have eB : ∀ o, E o ∈ B.toSubring := fun o => Algebra.subset_adjoin ⟨o, rfl⟩
  have w865836 : ∀ T, (∀ o : U, κ o ∈ T) → W.S j ≤ T → (∀ l, W.π α (W.f l₀ l) ∈ T) → B.toSubring ≤ T := fun T a b c => by
    rw [Algebra.adjoin_eq_ring_closure]
    refine closure_le.2 (Set.union_subset (Set.range_subset_iff.2 a) ?_)
    rintro _ ⟨_ | l | l, rfl⟩
    exacts [b (A.w842204.1 le_rfl).2.2, b (A.w618466 l), c l]
  have w676976 : W.S j ≤ B.toSubring := A.w842204.2 ⟨⟨fun a => hκ a ▸ B.algebraMap_mem ⟨a, iU a⟩, fun l => eB (some (.inl l))⟩, by
    have := B.algebraMap_mem ⟨(N : K)⁻¹, (v.V.valuation_le_one_iff _).1 (by simp [w541989 P])⟩
    rwa [show algebraMap U W.F _ = κ (N : K)⁻¹ from rfl, map_inv₀, map_natCast] at this, eB none⟩
  have w400965 : (G l₀).1 ≠ 0 := fun e => n₀ (by rw [show G l₀ = 0 from Subtype.ext e, map_zero])
  have g : ∀ l, W.π α (W.f l₀ l) = (G l).1 / (G l₀).1 := fun l => by
    rw [A.w254677 k, hG, hG, mul_div_mul_left _ _ (left_ne_zero_of_mul (hG l₀ ▸ w400965))]
  have w065344 : W.ζ 1 l₀ ≠ 0 := fun e => by simpa [w128585.f, e, w400965] using g l₀
  have w039685 := w865836 _ (fun o => by
    obtain ⟨a, b, w277002, bi, e⟩ := w865992 U w535036 o.2
    have u := w382939 ⟨_, le (A.w011437 b)⟩ b rfl ((v.V.valuation_eq_one_iff ⟨_, iU b⟩).1 (.of_mul_eq_one ⟨_, bi⟩ (Subtype.ext
      ((map_mul (algebraMap K ℂ) _ _).symm.trans (by rw [mul_inv_cancel₀ w277002]; rfl)))))
    rw [e, map_div₀, hκ, hκ]
    exact mem ⟨_, le (A.w011437 a)⟩ ⟨_, le (A.w011437 b)⟩ (fun e => by simp [e] at u) ((O.valuation_le_one_iff _).1 (by
      rw [map_div₀, u, div_one]; exact (O.valuation_le_one_iff _).2 (w998085 _ (A.w011437 a)))))
    (fun a m => div_one a ▸ mem ⟨a, le m⟩ 1 (by simp) (by simpa using w998085 ⟨a, le m⟩ m))
    fun l => g l ▸ mem _ _ n₀ ((O.valuation_le_one_iff _).1 (i0 l))
  have w656049 : B.toSubring ≤ Q' := fun a m => let ⟨b, _, e⟩ := w039685 m; e ▸ b.2
  let r : B →+* O := (z'.comp (inclusion w656049)).codRestrict O fun a =>
    let ⟨b, u, e⟩ := w039685 a.2; (congrArg z' (Subtype.ext e : b = inclusion w656049 a) ▸ mem_comap.1 u :)
  have w111573 : ∀ l, O.valuation (z (G l) / z (G l₀)) < 1 → (⟨_, eB (some (.inr l))⟩ : B) ∈ (maximalIdeal O).comap r := fun l h =>
    (O.valuation_lt_one_iff _).2 ((congrArg O.valuation ((congrArg z' (Subtype.ext (g l))).trans (hz _ _ n₀).snd)).trans_lt h)
  obtain ⟨x, hx⟩ := w766462 (O := U) (A := B) K v.V (g := (algebraMap K ℂ).comp U.subtype) ((algebraMap K ℂ).injective.comp Subtype.val_injective)
    (fun a => a.2) (fun a h => (w075560 v.V _ a.1).mp ((U.valuation_lt_one_iff a).mp h)) (fun _ _ h => Subtype.ext (κ.injective (congrArg Subtype.val h)))
    (Ideal.comap_ne_top r (maximalIdeal.isMaximal O).ne_top)
  obtain ⟨σ, y, hy⟩ := (pt D C s K W _ H N A j).1 ⊤ (3 * d ^ 2) B.toSubring x w676976 (w927693 A k (w536491 A P).w955998 (O' := ⊤)
    (S' := closure (Set.range (W.f l₀))) ⟨w218894, closure_le.2 (Set.range_subset_iff.2 (A.w250593 dvd_rfl _)), 1, one_mem _, one_ne_zero,
      by rw [inv_one]; exact one_mem _, fun a m => ⟨0, by rw [one_pow, one_mul]; exact w708049 (le_sup_right (a := w220534 W.F ⊤) m)⟩⟩ (A.w096560 j) w065344
    (fun l => Subring.subset_closure ⟨l, rfl⟩) ⟨by have := k.1; positivity, dvd_mul_right _ _⟩ (dvd_mul_right _ _) dvd_rfl w676976
    (map_le_iff_le_comap.2 (closure_le.2 (Set.range_subset_iff.2 fun l => eB (some (.inr l)))))
    (w865836 _ (fun o => w768671 (w320738 (O := ⊤) trivial)) (A.w936024 (dvd_mul_right _ _)) fun l => A.w470172 k (A.w250593 dvd_rfl _ l))
    ((w865836 _ (fun o => le_sup_right (b := w220534 W.F ⊤) (w320738 trivial)) (le_sup_left.trans le_sup_left) fun l =>
      (le_sup_right.trans le_sup_left : W.pS α _ ≤ _) ⟨_, Subring.subset_closure (Set.mem_range_self l), rfl⟩).trans w708049))
  have m := w711136 k hy.v509008
  have ev := fun l => (A.pull d α k y hy.v509008 _ _).1 (hy ⟨_, eB (some (.inr l))⟩)
  have t0 := w466273 A m w065344 fun l => (ev l).v509008
  have w008801 : ∀ l, x ⟨_, eB (some (.inr l))⟩ = σ (_ / _) := fun l => σ.symm_apply_eq.1 ((ev l).v584265 (A.w674406 m t0 l))
  obtain hx | ⟨w374815, hx⟩ := hx
  · obtain ⟨T, hT, u⟩ := (C.base 3 three_pos dvd_rfl).1.model.w344779 _ m
    exact ⟨T, hT, fun l a b => u (Finset.prod_eq_zero a (by simpa [t0] using (w008801 l).symm.trans (hx _ (w111573 l b))))⟩
  have fx : ∀ o : U, σ o.1 = o.1 := fun o =>
    (σ.symm_apply_eq.1 ((hy ⟨_, B.algebraMap_mem o⟩).v584265 (A.w688498 hy.v509008 (q o)))).symm.trans (w374815 o)
  have fx : v050344 K σ := fun a u => (U.mem_or_inv_mem ⟨a, u⟩).elim (fun h => fx ⟨_, h⟩) fun h =>
    inv_injective ((map_inv₀ σ a).symm.trans (fx ⟨_, h⟩))
  obtain ⟨y', u, mk, -⟩ := w575726 A fx hy.v509008
  obtain ⟨Ψ, t⟩ := A.act σ y y' u fx mk
  obtain ⟨ε, hε⟩ := w051149 (S := W.S j) (y := y') v fun a b => ⟨_, (hx ⟨a, w676976 b⟩).1, by
    have := (t.lv 3 w218894 a).2 (A.w936024 dvd_rfl b) y y' u _ mk w608540 (hy ⟨a, w676976 b⟩)
    rw [show Ψ a = a from w975370 A fx t b] at this
    exact σ.apply_symm_apply (x _) ▸ this⟩
  obtain ⟨_, u', mk', cg⟩ := w575726 A fx m
  obtain ⟨β, w383048, -, rfl⟩ := (w754151 D C σ d α y y' u k mk).1 _ u' mk'
  obtain ⟨i, -, -, w573381, T, hT, hu⟩ := P.w236842 d β y' w383048 ⟨_, A.v157470 hε⟩
  obtain ⟨-, -, c, c0, e⟩ := (C.ex 3 σ three_pos dvd_rfl (fx _ A.fin.2.1)).2 _ _ _ mk' cg
  refine ⟨T, hT, fun l a b => (hu l a).not_lt (((map_mul _ _ _).trans_le (mul_le_of_le_one_right'
    ((v.V.valuation_le_one_iff _).2 (w573381 l₀)))).trans_lt ((hx _).2 (w111573 l b)) |>.trans_eq' (congrArg _ ?_))⟩
  have := (map_ne_zero σ).2 t0
  rw [w008801, congrFun e l, congrFun e l₀, map_div₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

end w581521.w167885.w358809
