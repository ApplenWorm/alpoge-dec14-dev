import P.M32357
import P.M69088

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w570399
open Matrix w380013 w380013.w559729 w786757
open w692049 (w555103)
open w476069.v011509 (v157470 w150603)
open w933418 (v083616 v159054)
open LT.A (w509195)
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B]
variable {l : ℕ} {D : w063846} {𝔱 : w508236 D.n} {H : w555103 D.n l} {P : w427199 D.n ℂ}

theorem w670872 (m : w558391 D 𝔱 H P) : ∃ ρ : w509195 →* w427199 l ℤ, (∀ σ : w509195, w847231 H H (P⁻¹ * P.map σ) (ρ σ)) ∧ ∀ σ k, ρ σ k ∈ Set.range H.wt := by
  choose s hs using m.σ.base.1
  choose V hV using fun σ => (m.sj σ).w454046
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have r : ∀ (σ : w509195) k, ∃ j, ∀ V, w847231 H H (P⁻¹ * P.map σ) V → H.wt j = V k := fun σ k => ((m.sj σ).row (s k)).imp fun j h V w => by
    rw [w _ _ h, hs, single_one_vecMul]; rfl
  have q : ∀ (σ : w509195) V', w847231 H H (P⁻¹ * P.map σ) V' → V σ = V' := fun σ V' w => funext fun k =>
    let ⟨_, h⟩ := r σ k; (h _ (hV σ)).symm.trans (h _ w)
  refine ⟨⟨⟨V, q 1 1 fun i j h => ?_⟩, fun σ τ => q _ _ fun i j h => ?_⟩, hV, fun σ k => (r σ k).imp fun j h => h _ (hV σ)⟩
  · rw [show P.map (1 : w509195) = P from rfl, nonsing_inv_mul _ u] at h
    rw [vecMul_one, not_not.1 fun z => h (one_apply_ne z)]
  · rw [show P.map (σ * τ : w509195) = (P.map τ).map σ from rfl, ← mul_nonsing_inv_cancel_left P (P.map τ) u, Matrix.map_mul,
      ← mul_assoc, mul_apply] at h
    obtain ⟨a, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [hV τ a j fun z => right_ne_zero_of_mul h ((congrArg σ z).trans (map_zero σ)), hV σ i a (left_ne_zero_of_mul h), vecMul_vecMul]
theorem w232419 {S : Set (Fin l → ℤ)} (w427920 : S.Finite) (ρ : w509195 →* w427199 l ℤ) (r : ∀ σ k, ρ σ k ∈ S) (φ : A →+* A) (j : A →+* ℂ) {q : A}
    (c : ∀ w, φ w = w → ∃ m : ℤ, q ∣ w - m) (un : ∀ a b, IsUnit b → q ∣ a - b → IsUnit a) {t : Fin l → A} (w785716 : ∀ k, φ (t k) = t k)
    (ac : ∀ σ, (ρ σ).map (Int.castRingHom ℂ) *ᵥ ((σ.toRingHom.comp j) ∘ t) = j ∘ t)
    (sp : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → IsUnit (Int.castRingHom A ∘ v ⬝ᵥ t - Int.castRingHom A ∘ v' ⬝ᵥ t)) (ν : Fin l → ℤ) {z : Aˣ}
    (e : φ z = z) : ∃ u : Fin l → Aˣ, (∀ w, φ (v157470 u w) = v157470 u w) ∧ (∀ (σ : w509195) w, σ (j (v157470 u (w ᵥ* ρ σ))) = j (v157470 u w)) ∧
      ∀ w, q ∣ (v157470 u w).1 - (z ^ (w ⬝ᵥ ν)).1 ∧ ((∀ σ, (w ᵥ* ρ σ) ⬝ᵥ ν = 0) → v157470 u w = 1) := by
  classical
  let Γ := ρ.toHomUnits.range
  have w622497 : ∀ (γ : Γ) k, γ.1.1 k ∈ S := fun ⟨_, σ, h⟩ k => h ▸ r σ k
  have := w427920.to_subtype
  have : Finite Γ := .of_injective (fun γ k => (⟨_, w622497 γ k⟩ : S)) fun a b h =>
    Subtype.ext (Units.ext (funext fun k => congrArg Subtype.val (congrFun h k)))
  have := Fintype.ofFinite Γ
  let rr : w509195 →* Γ := ρ.toHomUnits.rangeRestrict
  let ev := Pi.evalRingHom fun _ : Γ => A
  let R : Subring (Γ → A) := (⨅ γ, (φ.comp (ev γ)).eqLocus (ev γ)) ⊓
    ⨅ (σ : w509195) (γ), ((σ.toRingHom.comp j).comp (ev γ)).eqLocus (j.comp (ev (rr σ * γ)))
  have w566685 : ∀ β, β ∈ R ↔ (∀ γ, φ (β γ) = β γ) ∧ ∀ (σ : w509195) γ, σ (j (β γ)) = j (β (rr σ * γ)) := fun β => by
    simp only [R, Subring.mem_inf, Subring.mem_iInf]; rfl
  have mv : ∀ {B : Type} [CommRing B] (f : A →+* B) (M : w427199 l ℤ) k, f ((M.map (Int.castRingHom A) *ᵥ t) k) =
      (M.map (Int.castRingHom B) *ᵥ (f ∘ t)) k := fun f M k => by simp [mulVec, dotProduct]
  obtain ⟨β, b, w747348, w583709⟩ := w548009 1 φ R q c (fun β b => ((w566685 β).1 b).1) (fun γ g => by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 fun h : (1⁻¹ : Γ).1.1 = γ⁻¹.1.1 => g (inv_injective (Subtype.ext (Units.ext h))).symm
    refine ⟨fun γ => (γ⁻¹.1.1.map (Int.castRingHom A) *ᵥ t) k, (w566685 _).2 ⟨fun γ => ?_, fun σ γ => ?_⟩, sp _ (w622497 _ k) _ (w622497 _ k) hk⟩
    · rw [mv, show φ ∘ t = t from funext w785716]
    · refine (mv (σ.toRingHom.comp j) _ k).trans ?_
      rw [mv, ← ac σ, mulVec_mulVec, ← Matrix.map_mul, show γ⁻¹ = (rr σ * γ)⁻¹ * rr σ by group]; rfl) e
  obtain ⟨f1, f2⟩ := (w566685 β).1 b
  choose U hU using fun γ => show IsUnit (β γ) from if g : γ = 1 then un _ _ z.isUnit (g ▸ w747348) else un _ _ isUnit_one (w583709 γ g)
  have w144888 : ∀ w, v157470 (fun k => ∏ γ, U γ ^ (γ.1.1 *ᵥ ν) k) w = ∏ γ, U γ ^ ((w ᵥ* γ.1.1) ⬝ᵥ ν) := fun w => by
    simp only [← dotProduct_mulVec, ← w476069.v011509.w232163, v157470, ← Finset.prod_zpow]; exact Finset.prod_comm
  have mp : ∀ {B : Type} [CommRing B] (f : A →+* B) w, f (v157470 (fun k => ∏ γ, U γ ^ (γ.1.1 *ᵥ ν) k) w) =
      (∏ γ, Units.map f.toMonoidHom (U γ) ^ ((w ᵥ* γ.1.1) ⬝ᵥ ν)).1 := fun f w => by
    simp only [w144888, ← map_zpow, ← map_prod]; rfl
  obtain rfl : (fun γ => (U γ).1) = β := funext hU
  refine ⟨_, fun w => (mp φ w).trans ?_, fun σ w => (mp (σ.toRingHom.comp j) _).trans ?_, fun w => ⟨?_, fun h => ?_⟩⟩
  · rw [w144888]; exact congrArg _ (Finset.prod_congr rfl fun γ _ => congrArg (· ^ _) (Units.ext (f1 γ)))
  · rw [mp, ← Equiv.prod_comp (Equiv.mulLeft (rr σ)) fun γ => Units.map j.toMonoidHom (U γ) ^ ((w ᵥ* γ.1.1) ⬝ᵥ ν)]
    exact congrArg _ (Finset.prod_congr rfl fun γ _ => congrArg₂ (· ^ ·) (Units.ext (f2 σ γ)) (by rw [vecMul_vecMul]; rfl))
  · rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, mp, Finset.prod_eq_single 1 (fun γ _ g => by
      rw [show Units.map _ (U γ) = 1 from Units.ext (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (w583709 γ g))), _root_.one_zpow])
      (by simp), show Units.map _ (U 1) = Units.map (Ideal.Quotient.mk _).toMonoidHom z from
        Units.ext (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 w747348)), ← map_zpow, show w ᵥ* (1 : Γ).1.1 = w from vecMul_one w]
    rfl
  · rw [w144888]; exact Finset.prod_eq_one fun ⟨_, σ, g⟩ _ => by subst g; exact (congrArg _ (h σ)).trans (zpow_zero _)
theorem w532284 {N : ℕ} {H : w555103 N l} (f : A →+* B) (u : Fin l → Aˣ) : (w150603 H u).map f = w150603 H fun k => Units.map f.toMonoidHom (u k) := by
  rw [w150603, w150603, diagonal_map (map_zero f)]
  exact congrArg _ (funext fun i => by simp only [v157470, ← map_zpow, ← map_prod]; rfl)

theorem w225675 (w : w460388) (w457948 : w405741) (pp : w187849) (ap : w394847) : w876214 := fun D C g s => by
  obtain ⟨c, c0, ap⟩ := ap D C g s
  have m := w457948 D C g
  obtain ⟨c', -, w858857⟩ := m.σ.w858857
  refine ⟨c + c' + 2, by omega, fun p _ e eg o ν z k w001209 => ?_⟩
  obtain ⟨⟨P, P', hP, hP'⟩, w564880⟩ := ap p e eg (by omega)
  subst eg
  change w558391 D e.𝔱 e.H₀ e.P₀ at m
  obtain ⟨ρ, w454046, r⟩ := w670872 m
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have h := v565840 w e.toLoc
  have un : ∀ k a b, IsUnit b → (p : e.W) ^ (k + 1) ∣ a - b → IsUnit a := fun k a b x y => h.v791575 fun t =>
    (h.mem b).1 (by simpa using t.sub ((dvd_pow_self _ k.succ_ne_zero).trans y)) (x.map _)
  obtain ⟨y, d, w223984, y2, -, w501625⟩ := w476069.w753623.v675756 (H := e.H₀)
    (w858857 c' le_rfl _ (w858303 h.hp (by omega) (v511422 (w962185 e.w836620 (w.2 p e.toLoc).2.1.1 h.w619158).1))).1
  obtain ⟨a, x, w273546, hx⟩ := w564880 {i | e.H₀.wt i = 0} (Subring.subtype _ ∘ y) 1
    (fun σ i j q => not_iff_not.1 ⟨(m.sj σ).w369883 q, (m.sj σ).w312908 q⟩) fun i => ⟨(y i).2, fun b => congrArg Subtype.val (y2 i b)⟩
  choose s hs using m.σ.base.1
  have w032096 : ∀ f : e.W →+* ℂ, f ∘ x ∈ w757551 e.H₀ := fun f i b => (congrArg f ((hx i).2.1 b)).trans (map_zero f)
  have am : ∀ (f : e.W →+* ℂ) i, v599770 e.H₀ i (f ∘ x) = f (ad e.H₀.L e.W x i i) := fun f i => congrFun₂ (w600122 f x) i i
  have lin : ∀ (f : e.W →+* ℂ) i, f (Int.castRingHom _ ∘ e.H₀.wt i ⬝ᵥ fun k => ad e.H₀.L e.W x (s k) (s k)) = v599770 e.H₀ i (f ∘ x) :=
    fun f i => by
      obtain ⟨t, ht⟩ := w327260 m.σ (w032096 f)
      rw [ht, dotProduct, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, ← am, ht, hs]; simp [Pi.single_apply]
  obtain ⟨v, v1, v2, v3⟩ := w232419 (Set.finite_range _) ρ r e.w836620 (w500984 e.toLoc) (fun x => ((w818208 w).2 p e.toLoc (by omega)).1 x (k + 1))
    (un k) (t := fun k => ad e.H₀.L e.W x (s k) (s k)) (fun k => (congrFun₂ (w600122 e.w836620 x) _ _).symm.trans (by
      rw [show e.w836620 ∘ x = x from funext fun i => (hx i).1])) (fun σ => funext fun k => by
      obtain ⟨j, q⟩ := (m.sj σ).row (s k)
      have := (lin (σ.toRingHom.comp (w500984 e.toLoc)) j).trans ((m.sj σ).w536605 (w032096 _) q)
      rw [w454046 σ _ _ q, hs, single_one_vecMul, ← mulVec_mulVec, show e.P₀.map σ *ᵥ (σ.toRingHom.comp (w500984 e.toLoc) ∘ x) =
        e.P₀ *ᵥ (w500984 e.toLoc ∘ x) from
        (w045393 σ.toRingHom e.P₀ (w500984 e.toLoc ∘ x)).trans ((congrArg (σ ∘ ·) w273546.symm).trans (.trans (funext fun i => by
          simp [v337716, w729349]) w273546)), mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec, am] at this
      exact .trans (by simp [mulVec, dotProduct]) this) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ q
      have t : ∀ i, (p : e.W) ^ (0 + 1) ∣ (Int.castRingHom _ ∘ e.H₀.wt i ⬝ᵥ fun k => ad e.H₀.L e.W x (s k) (s k)) - d i := fun i => by
        have := congrFun₂ (w600122 (H := e.H₀) (Subring.subtype _) y) i i
        rw [w223984, map_apply, diagonal_apply_eq] at this
        rw [w664341 _ ((lin _ i).trans (am _ i)), show (d i : e.W) = _ from this.symm, ← Matrix.sub_apply, ← L.w550753, w158843]
        exact Finset.dvd_sum fun c _ => (hx c).2.2.mul_right _
      exact un 0 _ _ ((w501625 i j q).map (Subring.subtype _)) (by convert (t i).sub (t j) using 1; simp; ring)) ν w001209
  have w817562 : ∀ v, (P * w150603 e.H₀ v * P').map (w500984 e.toLoc) = e.P₀ * (w150603 e.H₀ v).map (w500984 e.toLoc) * e.P₀⁻¹ := fun v => by
    rw [Matrix.map_mul, Matrix.map_mul]; exact congrArg₂ (· * _ * ·) hP hP'
  have pi : ∀ x, e.P₀ *ᵥ e.P₀⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  obtain ⟨θ, t1, t2, w823203⟩ := pp D p e.w ((P * w150603 e.H₀ v * P').map (w500984 e.toLoc)) ((P * w150603 e.H₀ v⁻¹ * P').map (w500984 e.toLoc)) D.y₀
    m.w641148.1.1 h.hp (fun x => by
      have : e.P₀⁻¹ * ad D.L ℂ x = ad e.H₀.L ℂ (e.P₀⁻¹ *ᵥ x) * e.P₀⁻¹ := by
        rw [← nonsing_inv_mul_cancel_left _ (ad e.H₀.L ℂ _) u, m.hm, pi, mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
      rw [w817562, w532284, mul_assoc, this, ← mul_assoc, mul_assoc e.P₀, w476069.v011509.w713257, ← mul_assoc, m.hm]
      simp only [mul_assoc, mulVec_mulVec])
    (by rw [w817562, w817562, mul_assoc, mul_assoc e.P₀ _ e.P₀⁻¹, nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc, mul_assoc e.P₀,
      ← Matrix.map_mul, w476069.v011509.w798973, Matrix.map_one _ (map_zero _) (map_one _), mul_one, mul_nonsing_inv _ u])
    (fun σ => by
      rw [w817562]
      refine w662521 u σ.toRingHom ?_
      rw [w150603, diagonal_map (map_zero _), diagonal_map (map_zero _)]
      exact w748279.2 fun i j q => by rw [w454046 σ i j q]; exact v2 σ _)
    (by
      have := (m.w133764 (e.P₀⁻¹ *ᵥ v337716 D.y₀)).1 (by
        rw [pi]; exact L.w101330.2 fun φ => L.w990276.1 m.w641148.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ))
      rw [w817562, w532284, ← mulVec_mulVec, ← mulVec_mulVec]
      refine (congrArg _ (funext fun i => ?_)).trans (pi _)
      rw [w150603, mulVec_diagonal]
      by_cases b : e.H₀.wt i = 0
      · rw [b, w476069.v011509.w378349, Units.val_one, one_mul]
      · rw [this i b, mul_zero])
    fun i j => ⟨(e.ι _).2, (e.ι _).2⟩
  exact ⟨θ, v, t2, w823203, by rw [t1, w817562, nonsing_inv_mul_cancel_right _ _ u]; rfl, fun k => w476069.v011509.w408466 v k ▸ v1 _,
    fun x => ⟨(pow_dvd_pow _ k.le_succ).trans (v3 x).1, fun b => (v3 x).2 fun σ => b σ _ (w454046 σ)⟩⟩
theorem w597207 {φ : A →+* A} {u : Fin l → Aˣ} (h : ∀ k, φ (u k) = u k) (w) : φ (v157470 u w) = v157470 u w :=
  congrArg Units.val (w476069.v011509.w341480 (S := (Units.map φ.toMonoidHom).eqLocus (.id _)) (fun k => Units.ext (h k)) w)
theorem w591913 {V : ValuationSubring ℂ} {ι : A →+* V} (h : v583964 p ι) {z : Aˣ} (e : z.1 = 2) {a b : ℤ} (d : a - b ≠ 0)
    (o : 2 ^ (a - b).natAbs < p) : IsUnit ((z ^ a).1 - (z ^ b).1) := by
  wlog g : b ≤ a generalizing a b
  · exact IsUnit.sub_iff.1 (this (a := b) (b := a) (by omega) (by rwa [← Int.natAbs_neg, neg_sub]) (by omega))
  obtain ⟨r, rfl⟩ := Int.le.dest g
  rw [add_sub_cancel_left] at d o
  rw [_root_.zpow_add, Units.val_mul, ← mul_sub_one, zpow_natCast, Units.val_pow_eq_pow_val, e]
  have : (1 : ℤ) < 2 ^ r := one_lt_pow₀ one_lt_two (by omega)
  have o : (2 : ℤ) ^ r < p := by exact_mod_cast o
  exact (Units.isUnit _).mul (by simpa using h.int (m := 2 ^ r - 1) fun t => by have := Int.le_of_dvd (by omega) t; omega)

theorem w914245 : w243624 := fun w w457948 w962180 D C g s => by
  obtain ⟨c, c0, w962180⟩ := w962180 D C g s
  have m := w457948 D C g
  obtain ⟨ν₁, h₁⟩ := w476069.gen (fun s : {s : Fin g.s.N × Fin g.s.N // g.H.wt s.1 ≠ g.H.wt s.2} => g.H.wt s.1.1 - g.H.wt s.1.2)
    fun s => sub_ne_zero.2 s.2
  refine ⟨c + ∑ s : Fin g.s.N × Fin g.s.N, 2 ^ (g.H.wt s.1 ⬝ᵥ ν₁ - g.H.wt s.2 ⬝ᵥ ν₁).natAbs + 2, by omega, fun p _ e eg o F w368920 => ?_⟩
  replace w962180 := w962180 p e eg (by omega)
  subst eg
  change w558391 D e.𝔱 e.H₀ e.P₀ at m
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have h := v565840 w e.toLoc
  have cm : ∀ {r s t : ℕ} (a : Matrix (Fin r) (Fin s) e.W) (b : Matrix (Fin s) (Fin t) e.W), w364621 e (a * b) = w364621 e a * w364621 e b :=
    fun a b => Matrix.map_mul (f := w500984 e.toLoc)
  have q : w125289 e.H e.H₀ (w364621 e F * e.P₀) := ⟨e.hH.1, m.σ, fun x => by
    rw [Matrix.mul_assoc, m.hm, ← Matrix.mul_assoc, w368920.fr.1.2.1, e.hH.2.1, mulVec_mulVec, Matrix.mul_assoc], fun y => by
      obtain ⟨S, a, -⟩ := w368920.sec
      exact ⟨(e.P₀⁻¹ * w364621 e S) *ᵥ y, by
        rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u, ← cm, a]
        exact (congrArg (· *ᵥ y) (Matrix.map_one _ (map_zero (w500984 e.toLoc)) (map_one _))).trans (one_mulVec y)⟩, fun x b => by
      rw [← mulVec_mulVec]
      refine (Submodule.span_le (p := (w757551 e.H).comap (w364621 e F).mulVecLin)).2 ?_
        (L.w395428.2 (L.w101330.1 ((m.w133764 x).2 b)) : e.P₀ *ᵥ x ∈ _)
      rintro _ ⟨a, b, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun i => (Complex.ofReal_ratCast (a i)).symm : _ = v337716 (w729349 a)) (w368920.fr.2.2 a b)⟩
  obtain ⟨V, w454046⟩ := q.w454046
  have one : ∀ k ν (z : e.Wˣ), e.w836620 z = z → ∃ θ v, (∀ k, e.w836620 (v k).1 = v k) ∧ v747052 D p θ ∧ v159054 θ D.y₀ = D.y₀ ∧
      w364621 e F * v083616 θ = w364621 e (w150603 e.H v * F) ∧ ∀ i, (p : e.W) ^ k ∣ (v157470 v (e.H.wt i)).1 - (z ^ (e.H.wt i ⬝ᵥ ν)).1 := fun k ν z f => by
    obtain ⟨ν, rfl, -⟩ := q.lift w454046 ν
    obtain ⟨θ, v, a1, a2, a3, w560602, w531508⟩ := w962180 ν z k f
    refine ⟨θ, fun k => v157470 v (V k), fun k => w597207 w560602 _, a1, a2, ?_, fun i => by rw [w886156, dotProduct_mulVec]; exact (w531508 _).1⟩
    rw [← mul_nonsing_inv_cancel_right _ (v083616 θ) u, a3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cm]
    rw [show w364621 e (w150603 e.H₀ v) = _ from w532284 (w500984 e.toLoc) v, show w364621 e (w150603 e.H fun k => v157470 v (V k)) = _ from w532284 (w500984 e.toLoc) _,
      w454046.w150603, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
    simp only [v157470, map_prod, map_zpow]
  have w317680 : ∀ v, (∀ k, e.w836620 (v k).1 = v k) → w150603 e.H v ∈ w931492 e := fun v f => ⟨w476069.v011509.w468405.2 ⟨v, fun _ => ⟨trivial, trivial⟩, rfl⟩,
    (w532284 _ v).trans (congrArg _ (funext fun k => Units.ext (f k)))⟩
  refine ⟨fun k t ⟨a, b⟩ => ?_, ?_⟩
  · obtain ⟨v, -, rfl⟩ := w476069.v011509.w468405.1 a
    rw [← Finset.univ_prod_mulSingle v]
    refine Finset.prod_induction _ (fun v => ∃ θ, ∃ t' ∈ w931492 e, v747052 D p θ ∧ v159054 θ D.y₀ = D.y₀ ∧ w364621 e F * v083616 θ = w364621 e (t' * F) ∧
      w686899 p k t' (w150603 e.H v)) (fun v v' ⟨θ, t, a1, ⟨d, a2, a3⟩, w560602, w531508, w142267⟩ ⟨θ', t', w747348, ⟨d', w583709, w462446⟩, w810668, w623347, w355749⟩ =>
        ⟨θ * θ', t * t', ⟨mul_mem a1.1 w747348.1, by rw [Matrix.map_mul, a1.2, w747348.2]⟩, ⟨_, a2.mul_left w583709, K.w138600 a3 w462446⟩,
          by rw [w354353, w810668, w560602], by rw [K.w728465, ← Matrix.mul_assoc, w531508, cm, Matrix.mul_assoc, w623347, ← cm, Matrix.mul_assoc],
          w476069.v011509.w119666 v v' ▸ w942315 w142267 w355749⟩) ?_ fun r _ => ?_
    · obtain ⟨θ, v, a1, a2, a3, w560602, w531508⟩ := one k 0 1 (map_one _)
      exact ⟨θ, _, w317680 v a1, a2, a3, w560602, fun i j => by
        rw [w150603, w150603, diagonal_sub, diagonal_apply]
        exact ite_mem.2 ⟨fun _ => Ideal.mem_span_singleton.2 (by simpa [v157470] using w531508 i), fun _ => zero_mem _⟩⟩
    obtain ⟨i, hi⟩ := e.hH.1.base.1 r
    obtain ⟨θ, v', a1, a2, a3, w560602, w531508⟩ := one k (Pi.single r 1) (v r) (by
      simpa [w150603, hi, w476069.v011509.w408466] using congrFun₂ b i i)
    exact ⟨θ, _, w317680 v' a1, a2, a3, w560602, fun i j => by
      rw [show Pi.mulSingle r (v r) = fun k => v r ^ (Pi.single r 1 : _ → ℤ) k from funext fun k => by
        by_cases g : k = r <;> simp [g], w150603, w150603, diagonal_sub, diagonal_apply, w476069.v011509.w232163]
      exact ite_mem.2 ⟨fun _ => Ideal.mem_span_singleton.2 (w531508 i), fun _ => zero_mem _⟩⟩
  obtain ⟨z, hz⟩ : IsUnit (2 : e.W) := by simpa using h.int (m := 2) fun z => by have := Int.le_of_dvd two_pos z; omega
  obtain ⟨θ, v, a1, a2, a3, w560602, w531508⟩ := one 1 ν₁ z (by rw [hz, map_ofNat])
  refine ⟨θ, fun i => v157470 v (e.H.wt i), ⟨a2, a3, w368920.fr.1, w560602.trans (cm _ _), fun i j b => h.v791575 fun t => (h.mem _).1 ?_
    ((w591913 h hz (sub_dotProduct _ _ ν₁ ▸ h₁ ⟨(i, j), b⟩) ?_).map _), fun i b => by simp [b, w476069.v011509.w378349],
    fun i => ⟨i, w597207 a1 _, rfl⟩⟩, fun i => w597207 a1 _⟩
  · convert t.sub (pow_one (p : e.W) ▸ (w531508 i).sub (w531508 j)) using 1; ring
  · exact (Finset.single_le_sum (f := fun s : Fin e.s.N × Fin e.s.N => 2 ^ (e.H.wt s.1 ⬝ᵥ ν₁ - e.H.wt s.2 ⬝ᵥ ν₁).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))).trans_lt ((Nat.le_add_left _ c).trans_lt ((Nat.le_add_right _ 2).trans_lt o))

end w581521.w556393.w570399
