import P.M01729
import P.M60084
import P.M81176
import P.M48566
import P.M74715

namespace w595962

open w807688 NumberField Module Height w814108
open scoped IntermediateField

def w764206 (n : ℕ) : ℕ := (2 ^ n).factorial * n

def w168538 (n : ℕ) : ℕ := w764206 n + (n.factorial ^ ((w764206 n ^ w764206 n + 1) *
  (2 * (w764206 n ^ w764206 n) ^ 2)) * 2 ^ w764206 n + 2) ^ w764206 n

variable {n : ℕ} {K : w870640} [NumberField K] {G : Type} [Monoid G] [Fintype G] {ρ : v419327 K →* G}

theorem w913812 (hK : finrank ℚ K ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset w340002, ∀ s : v419327 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) :
    ∃ (L : w870640) (_ : NumberField L), finrank ℚ L ≤ w764206 n ∧ ∀ s : v419327 K, (∀ z ∈ L, s.1 z = z) ↔ ρ s = 1 := by
  classical
  let w : v419327 K →* AddMonoid.End (G → ZMod 2) :=
    { toFun := fun s => (LinearMap.funLeft ℤ (ZMod 2) (· * ρ s)).toAddMonoidHom
      map_one' := AddMonoidHom.ext fun y => funext fun x => congrArg y (by simp)
      map_mul' := fun s t => AddMonoidHom.ext fun y => funext fun x => congrArg y (by simp [mul_assoc]) }
  have one (s : v419327 K) (e : ρ s = 1) (y : G → ZMod 2) : w s y = y :=
    funext fun x => congrArg y (by simp [e])
  obtain ⟨Z, w512847⟩ := h
  obtain ⟨L, _, -, d, k⟩ := w235671 (K := K) w (N := 0) (c := 2 ^ n) (Set.toFinite _)
    ((Set.ncard_le_card _).trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
      exact Nat.pow_le_pow_right two_pos hG)) ⟨Z, fun s e y _ => one s (w512847 s e) y⟩
  refine ⟨L, inferInstance, d.trans (Nat.mul_le_mul_left _ hK), fun s => (k s).trans
    ⟨fun e => by_contra fun o => ?_, fun e y _ => one s e y⟩⟩
  have : (Pi.single 1 1 : G → ZMod 2) (1 * ρ s) = (Pi.single 1 1 : G → ZMod 2) 1 :=
    congrFun (e (Pi.single 1 1) (zero_smul _ _)) 1
  rw [one_mul, Pi.single_eq_of_ne o, Pi.single_eq_same] at this
  exact zero_ne_one this

theorem w816293 (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset w340002, ∀ s : v419327 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1)
    (u : ∀ (w : w793557 K) (E : v200799 w) (s : v419327 K), n < E.p → w963085 E.e 1 s.1 → ρ s = 1) :
    ∃ (L : w870640) (_ : NumberField L) (a : L), finrank ℚ L ≤ w168538 n ∧ mulHeight₁ a ≤ w168538 n ∧
      ∀ s t : v419327 K, s.1 a = t.1 a → ρ s = ρ t := by
  obtain ⟨L, _, d, k⟩ := w913812 hK.1 hG h
  have D := w800091 d n.factorial_ne_zero fun p hp m => hp.dvd_factorial.2 (not_lt.1 fun l => by
    have := Fact.mk hp
    refine w421137 (K := K) (fun o => ?_) (fun w hw g ⟨E, e⟩ => (k g).2 (u w E g ?_ e)) m
    · exact (l.trans_le ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) o).trans hK.2)).false
    · have := (E.above _).1 hw
      rw [Int.cast_natCast, show (((p : 𝓞 K) : K) : w340002) = p by simp, map_natCast, w217432.w711555.w623558] at this
      rwa [(Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 this])
  obtain ⟨a, i, g, c⟩ := w823596.w450817.v049468 d D
  refine ⟨L, inferInstance, a, d.trans (Nat.le_add_right _ _),
    (w823596.w738816 i (by exact_mod_cast Nat.succ_pos _) c).trans ?_, fun s t e => ?_⟩
  · exact_mod_cast (Nat.pow_le_pow_right (Nat.succ_pos _) d).trans (Nat.le_add_left _ _)
  have : ((t⁻¹ * s).1.toRingHom.comp (algebraMap L w340002)).toRatAlgHom = (algebraMap L w340002).toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a), g]
      rfl
    · rintro _ rfl
      exact (t.1.symm_apply_eq).2 e
  rw [← mul_inv_cancel_left t s, map_mul, (k (t⁻¹ * s)).1 fun z m => DFunLike.congr_fun this ⟨z, m⟩, mul_one]

theorem w209785 : w789507 := by
  classical
  obtain ⟨W, hW, e⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((w227343 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, w217432.w686899.w980339 (w217432.w686899.map w935250 (w217432.w686899.v563674 .snd)), fun _ => rfl⟩
  have hD : Computable w764206 := by
    unfold w764206
    fun_prop
  have hH : Computable w168538 := by
    unfold w168538
    fun_prop
  refine ⟨fun n => W (w168538 n) * n ^ W (w168538 n), by fun_prop, fun n K _ G _ _ hK hG => ?_⟩
  obtain ⟨Z, c, m⟩ := w881394 (w227343 ((w168538 n * w168538 n) ^ w168538 n *
    2 ^ w168538 n * w168538 n ^ w168538 n) (w168538 n + 1))
  rw [← e] at c
  let ι : w340002 →+* ℂ := (IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ)
  let P (x : ℂ × (Z → G)) (ρ : v419327 K →* G) : Prop :=
    ∃ a, ι a = x.1 ∧ ∀ s : v419327 K, ∃ z : Z, ι (s.1 a) = z ∧ ρ s = x.2 z
  refine ⟨(Z ×ˢ Finset.univ).image fun x => if h : ∃ ρ, P x ρ then h.choose else 1,
    Finset.card_image_le.trans ?_, fun ρ h u => ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    exact Nat.mul_le_mul c ((Nat.pow_le_pow_left hG _).trans (Nat.pow_le_pow_right (finrank_pos.trans_le hK.1) c))
  obtain ⟨L, _, a, d, l, k⟩ := w816293 hK hG h u
  have mem (s : v419327 K) : ι (s.1 a) ∈ Z := by
    obtain ⟨q, p, o, r⟩ := w474886 (ι.comp (s.1.toRingHom.comp (algebraMap L w340002))) d l
    exact m _ q p o r
  have p : P (ι a, fun z => if h : ∃ s : v419327 K, ι (s.1 a) = z then ρ h.choose else 1) ρ :=
    ⟨a, rfl, fun s => ⟨⟨_, mem s⟩, rfl, by
      have h : ∃ t : v419327 K, ι (t.1 a) = ι (s.1 a) := ⟨s, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact k _ _ (ι.injective h.choose_spec).symm⟩⟩
  refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨mem 1, Finset.mem_univ _⟩,
    (dite_eq_left ⟨ρ, p⟩).trans (MonoidHom.ext fun s => ?_)⟩
  obtain ⟨b, hb, q⟩ := (⟨ρ, p⟩ : ∃ ρ, P _ ρ).choose_spec
  obtain ⟨b', hb', q'⟩ := p
  obtain ⟨z, z₁, z₂⟩ := q s
  obtain ⟨z', z₃, w094868⟩ := q' s
  rw [z₂, w094868, Subtype.ext (z₁.symm.trans ((ι.injective (hb.trans hb'.symm) ▸ rfl : ι (s.1 b) = ι (s.1 b')).trans z₃))]

end w595962
