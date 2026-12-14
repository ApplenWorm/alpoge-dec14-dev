import P.M76183

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w358809
open Matrix NumberField w581521.w933418 w128585 w864864
open Subring (inclusion)

theorem v325187 {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : f = g) (a : A) : f a = g a := RingHom.congr_fun h a
theorem v302180 (w777486 : w062823) {D : w063846} {d L : ℕ} (𝓗 : Set (w427199 D.n ℚ)) (h : ∀ α ∈ 𝓗, w940399 D D d α) (l : w143928 L) : ∃ (I : Type) (_ : Finite I)
    (α : I → w427199 D.n ℚ), (∀ i, α i ∈ 𝓗) ∧ ∀ β ∈ 𝓗, ∃ i, ∃ γ ∈ D.w499190 L, β = w277309 γ.1 * α i := by
  obtain ⟨𝒮, k⟩ := (w777486 D).2.2.1 d L l
  choose α a γ b c using fun i : {β : 𝒮 // ∃ α ∈ 𝓗, ∃ γ ∈ D.w499190 L, α = w277309 γ.1 * β} => i.2
  refine ⟨_, inferInstance, α, a, fun β m => ?_⟩
  obtain ⟨β₀, u, g, w, e⟩ := k β (h β m)
  exact ⟨⟨⟨β₀, u⟩, β, m, g, w, e⟩, _, mul_mem w (inv_mem (b _)), by rw [c, ← mul_assoc, ← w697218, inv_mul_cancel_right]; exact e⟩
theorem v485831 {n : ℕ} (h : n ≠ 0) (V : ValuationSubring ℂ) : ∃ (ζ : V) (ω : w340002), IsPrimitiveRoot ζ n ∧ ω.1 = ζ :=
  have k := Complex.isPrimitiveRoot_exp n h
  have i := k.isIntegral h.bot_lt
  ⟨⟨_, v974137.T.w090660 (R := ℤ) i V fun n => by simp⟩, ⟨_, mem_algebraicClosure_iff'.2 i.tower_top⟩,
    .of_map_of_injective (f := V.subtype) k Subtype.val_injective, rfl⟩
theorem w570223 {p L : ℕ} [Fact p.Prime] {v : v921748 p} {D : w063846} {C : D.v410370} {s : v088177} {a : w289150 v C s L} {γ x y E} (g : γ ∈ D.w499190 L)
    (h : a.w662836 x (v089970 γ y) E) : a.w662836 x y (E * v083616 (w277309 γ.1)) :=
  ((a.fr _ _ _ h).2.2 _ _).2 ⟨γ⁻¹, inv_mem g, by rw [← w963817, inv_mul_cancel, v834731], by
    rw [← w743427, Matrix.mul_assoc, ← w728465, ← w697218, mul_inv_cancel, Units.val_one, w086039, w501138, Matrix.mul_one]⟩
section
variable {N m : ℕ} {a b c d : w427199 N ℂ} {r : ℂ} {E E' : Matrix (Fin N) (Fin m) ℂ} {q : w427199 m ℂ}
theorem v817012 (h : r • (a * b) = c * d) (t : E' * q = b * E) : r • (a * E' * q) = c * (d * E) := by
  rw [Matrix.mul_assoc, t, ← Matrix.mul_assoc, ← Matrix.smul_mul, h, Matrix.mul_assoc]
theorem v745273 (h : E.rank = N) (t : a * E = b * E) : a = b := by
  obtain ⟨X, h⟩ := w686974 h
  rw [← mul_one a, ← h, ← Matrix.mul_assoc, t, Matrix.mul_assoc, h, mul_one]
end

theorem w550517 (w453864 : w340091) (w107538 : w951829) (w278648 : w877933) (w619158 : w942839) (w777486 : w062823) (w754151 : w397094) (pt : v441779) (reg : w672629) (w043961 : w749992) (w528532 : w306797)
    (sat : w404137) : w930921 := fun D C s K W _ H N A p _ v P _ _ M _ a ⟨R, _, δ, ι, h⟩ a' ⟨R', _, δ', ι', h'⟩ e o α₀ => by
  obtain ⟨I, _, α, hα, rep⟩ := v302180 w777486 (w263970 v D (3 * M) e o α₀) (fun _ m => m.1) δ.w797567.w955998.1
  obtain ⟨_, _, un, q, w729349, w153357⟩ := w667821 A P w619158 sat h
  obtain ⟨_, _, -, q', w300016, pn'⟩ := w667821 A P w619158 sat h'
  have cn := Nat.Coprime.mul_left w729349 w300016
  have n0 : q * q' ≠ 0 := fun z => P.pr.1.ne_one (by simpa [z] using cn)
  have p0 : ∀ (F : Type) [Field F] [CharZero F], IsUnit (p : F) := fun F _ _ => .mk0 _ (Nat.cast_ne_zero.2 P.pr.1.ne_zero)
  obtain ⟨ζ, ω, w597673, hω⟩ := v485831 n0 v.V
  have w802905 : ω ^ (q * q') = 1 := Subtype.ext ((congrArg (· ^ _) hω).trans (congrArg Subtype.val w597673.pow_eq_one))
  obtain ⟨w459056, hd, hW⟩ := w269440 A w107538 w278648 δ.w797567.w368920
  obtain ⟨w526586, hd', -⟩ := w269440 A w107538 w278648 δ'.w797567.w368920
  obtain ⟨B₀, _, pr, μ, μ', ρ, c, c', w, d₀, z, w902116⟩ := w007793 A (fun i => (hα i).1) δ.w797567.le δ'.w797567.le (fun l a => hW l a ▸ (w459056 l a).2) hd' n0 w802905
  have w097175 := z.v207258 A δ.w797567.le δ'.w797567.le fun i => (hα i).1
  have op := fun i => z.v847465 A i δ.w797567.le δ'.w797567.le reg w902116 (hα i).1 δ.w797567.w955998 δ'.w797567.w955998
  have w247127 : w ^ (q * q') = 1 := sub_eq_zero.1 (z.inj _ fun i => by rw [map_sub, map_pow, z.w383109, ← map_pow, w802905, map_one, map_one, sub_self])
  have w080424 : ∀ l k, d₀ l (w ^ k) = 0 := fun l k => by
    rw [Derivation.leibniz_pow, z.inj (d₀ l w) fun i => (z.w457948 i l w).trans (w771749 _ n0 (by rw [← map_pow, w247127, map_one])), smul_zero, smul_zero]
  obtain ⟨Q, _, η, β, η', e1, e2, w694113, w033666, w574061, w606797, dq⟩ := w432498 w453864 (ι.comp δ.lam) μ (ι'.comp δ'.lam) μ' (fun o : w131897 a (q * q') ζ => o.1.1)
    (fun o => w ^ o.1.2) (fun o : w131897 a' (q * q') ζ => o.1.1) fun o => w ^ o.1.2
  have u : IsUnit (p : Q) := map_natCast (β.comp ρ) p ▸ (p0 ℚ).map (β.comp ρ)
  have l1 : ∀ b, β (μ b) ∈ w731077 p (η.range ⊔ η'.range) := fun b => w807713 (le_sup_left (a := η.range) ⟨_, v325187 e1 b⟩)
  have w079641 : ∀ b, β (μ' b) ∈ w731077 p (η.range ⊔ η'.range) := fun b => w807713 (le_sup_right (a := η.range) ⟨_, v325187 e2 b⟩)
  have w166225 : ∀ b, β (ρ b) ∈ w731077 p (η.range ⊔ η'.range) := fun r => by
    obtain ⟨k, n, t, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd r.den_nz p P.pr.1.ne_one
    obtain ⟨t, g⟩ := (w822359 h.cp.2.1 (mt Int.natCast_dvd_natCast.1 t) (b := n) (by simp)).exists_right_inv
    have x := congrArg (β.comp ρ) r.mul_den_eq_num
    have g := congrArg η g
    simp only [e, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, map_intCast, map_one, RingHom.comp_apply] at x g
    exact ⟨k, le_sup_left (a := η.range) ⟨r.num * t, by rw [map_mul, map_intCast]; linear_combination p ^ k * β (ρ r) * g - η t * x⟩⟩
  have it : ∀ b, IsIntegral (w731077 p (η.range ⊔ η'.range)) (β b) := fun b => (w846476 z.inj (P := (w731077 p (η.range ⊔ η'.range)).comap β) fun i =>
    w277693 (S' := .map (pr i) _) (sup_le (sup_le (b := W.pS _ _) (fun a m => w708049 ⟨_, l1 ⟨a, m⟩, v325187 (z.m i) _⟩) fun _ ⟨a, m, e⟩ =>
      w708049 ⟨_, w079641 ⟨a, m⟩, (v325187 (z.m' i) _).trans e⟩) (w009868 fun r => ⟨_, w166225 r, eq_ratCast ((pr i).comp ρ) r⟩))
      ((op i).1 ⟨b, rfl⟩)).map_of_comp_eq ((β.comp (Subring.subtype _)).codRestrict _ fun a => a.2) β rfl
  obtain ⟨B, j, j', rfl, rfl, fin, w812121, all, w187344⟩ := order u η η' (fun o : Option (_ × _) => β (o.elim c' fun x => c x.1 x.2)) (β w)
    (fun _ => it _) (IsIntegral.of_pow n0.bot_lt (by rw [← map_pow, w247127, map_one]; exact isIntegral_one)) fun T l g t b =>
      (w574061.ge.trans (sup_le (sup_le ((le_sup_left.trans w807713).trans l) fun _ ⟨b, e⟩ => e ▸ w902116 (T.comap β) (fun a => l (l1 a))
        (fun a => l (w079641 a)) (fun a => l (w166225 a)) (fun a b => g (some (a, b))) (g none) t b) ((le_sup_right.trans w807713).trans l))) trivial
  clear l1 w079641 w166225 it w574061
  have f1 : β.comp (μ.comp (inclusion δ.w797567.le)) = (B.subtype.comp j).comp (ι.comp δ.φ) := congrArg (·.comp (inclusion δ.w797567.le)) e1.symm
  have f2 : β.comp (μ'.comp (inclusion δ'.w797567.le)) = (B.subtype.comp j').comp (ι'.comp δ'.φ) := congrArg (·.comp (inclusion δ'.w797567.le)) e2.symm
  have gi := (v187437 (v187437 δ.iso ι) (B.subtype.comp j)).1
  obtain ⟨fl, li, w785716⟩ := w704916.P.w983160 s _ _ _ Q _ _ _ _ d₀ c β _ _ (w805030 (A.w368920 _).2.2.1 (β.comp (μ.comp (inclusion δ.w797567.le)))) w097175 (f1 ▸ gi)
    (f2 ▸ (v187437 (v187437 δ'.iso ι') (B.subtype.comp j')).1)
  rw [f1, f2] at w785716
  obtain ⟨k, w010438, w382967⟩ : ∃ (k : ℕ) (w010438 : w427199 s.N B), w010438.map B.subtype = ((p ^ k : ℕ) : Q) • ((δ'.g.map ι').map (B.subtype.comp j') * c.map β *
      ((δ.g.map ι).map (B.subtype.comp j))⁻¹) := by
    generalize (_ : w427199 s.N Q) * (_ : w427199 s.N Q) = g
    obtain ⟨k, t⟩ := w405995 fun x : _ × _ => all (g x.1 x.2)
    exact ⟨k, of fun a b => ⟨_, t (a, b)⟩, Matrix.ext fun a b => congrArg (· * g a b) (Nat.cast_pow p k).symm⟩
  have cm : ∀ x : Q →+* ℂ, (p : ℂ) ^ k • (δ'.g.map ((x.comp (B.subtype.comp j')).comp ι') * c.map (x.comp β)) =
      w010438.map (x.comp B.subtype) * δ.g.map ((x.comp (B.subtype.comp j)).comp ι) := fun x => by
    have := congrArg (fun g => (g * (δ.g.map ι).map (B.subtype.comp j)).map x) w382967
    simp only [smul_mul_assoc, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 gi.1)] at this
    rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_mul, Matrix.map_mul, map_natCast, Nat.cast_pow] at this
    exact this.symm
  have w139820 : ∀ {F : Type} [Field F] {i} {ε : (pr i).range →+* F} {x : Q →+* F}, ε.comp (pr i).rangeRestrict = x.comp β →
      ∀ (b : (pr i).range) m, ε b = x (j (ι (δ.φ ⟨b.1, m⟩))) := fun t b m => (congrArg _ (Subtype.ext (v325187 (z.m _) ⟨b.1, δ.w797567.le m⟩).symm)).trans
    ((v325187 t _).trans (congrArg _ (v325187 f1 ⟨b.1, m⟩)))
  have al : ∀ b, (b ∈ Set.range (j' ∘ a'.t) ∨ ∃ r r', b = w010438 r r') → ∀ (F : Type) [Field F] [CharZero F] (x : B →+* F),
      IsAlgebraic (x.comp j).range (x b) := fun b m F _ _ x => by
    obtain ⟨y, rfl⟩ := w428101 u all x (p0 F)
    let y' := (algebraMap F (AlgebraicClosure F)).comp y
    let T := w362915 ((y.comp B.subtype).comp j).range (AlgebraicClosure F)
    have m1 : ∀ r, y' (j r) ∈ T := fun r => (isAlgebraic_algebraMap (A := F) (((y.comp B.subtype).comp j).rangeRestrict r)).algebraMap
    obtain ⟨i, ε, t⟩ := v236714 z.inj (y'.comp β)
    have w066881 : ∀ b, y' (β b) ∈ T := fun b => (congrArg (· ∈ T) (v325187 t b)).mp (w688745 (op i).2 (z.v121055 i).2.2
      (fun l => (z.v121055 i).1 (δ.w797567.le (A.w618466 l))) ε T (fun _ => w048256) (fun l => (congrArg (· ∈ T) (w139820 t ⟨_, _⟩ (A.w618466 l))).mpr (m1 _)) _)
    have w894543 : ∀ r, y' (j' (ι' r)) ∈ T := fun r => w048256 (w723427 w453864 δ'.w779923.1 ((y'.comp (B.subtype.comp j')).comp ι') T
      (fun l => (congrArg (y' · ∈ T) (v325187 f2 _)).mp (w066881 _)) r)
    refine (isAlgebraic_algebraMap_iff (algebraMap F (AlgebraicClosure F)).injective).1 (show y' b ∈ T from ?_)
    obtain ⟨l, rfl⟩ | ⟨r, r', rfl⟩ := m
    · exact (congrArg (fun r => y' (j' r) ∈ T) (h'.t l).1).mpr (w894543 _)
    rw [← w144338 (v187437 δ.iso ι).1.1] at w382967
    refine (congrArg (y' · ∈ T) (congrFun₂ w382967 r r')).mpr (mul_mem (natCast_mem (T.toSubring.comap y') _)
      (w925655 (w925655 ?_ ?_) ?_ r r'))
    exacts [fun _ _ => w894543 _, fun _ _ => w066881 _, fun _ _ => m1 _]
  refine ⟨B, _, j, j', ⟨_, w812121⟩, ζ, k, w010438, ⟨fin, _, cn, Subtype.ext ((map_pow β _ _).symm.trans (w247127 ▸ map_one β)), w597673.pow_eq_one⟩,
    fun x x' Γ => ⟨?_, ?_⟩, Nat.cast_pow (α := B) p k ▸ (v217777 w382967).1 fl li, fun i => ?_, fun b m => ⟨w824927 j b (al b m), al b m⟩,
    fun i₀ f co F _ _ O x w726451 => ?_⟩
  · rintro ⟨x, w482496, rfl, rfl, rfl⟩
    obtain ⟨y, hy⟩ := w428101 u all (w427383 v x) (p0 ℂ)
    obtain ⟨i, ε, t⟩ := v236714 z.inj (y.comp β)
    have t1 : (y.comp β).comp μ = (w427383 v ((x.comp j).comp ι)).comp δ.lam :=
      (congrArg y.comp e1.symm).trans (congrArg (RingHom.comp · (j.comp (ι.comp δ.lam))) hy)
    have t2 : (y.comp β).comp μ' = (w427383 v ((x.comp j').comp ι')).comp δ'.lam :=
      (congrArg y.comp e2.symm).trans (congrArg (RingHom.comp · (j'.comp (ι'.comp δ'.lam))) hy)
    have r : ∀ (b : B) k, b.1 = β (w ^ k) → x b = ζ ^ k := fun b k t => by
      rw [← w482496, ← map_pow]; exact congrArg x (Subtype.ext (t.trans (map_pow β w k)))
    obtain ⟨γ, m, y', g, g', t⟩ := z.v037707 A P pt w754151 w043961 δ.w797567 δ'.w797567 δ.w073250 (hα i) (op i).2 ε t
      (fun b c t => (v325187 t1 b).trans (w153357 _ ζ n0 (dvd_mul_right _ _) w597673 (x.comp j) (fun o => r _ _ (w694113 o)) b c t))
      fun b c t => (v325187 t2 b).trans (pn' _ ζ n0 (dvd_mul_left _ _) w597673 (x.comp j') (fun o => r _ _ (w033666 o)) b c t)
    refine ⟨γ, m, y', _, _, (h.on _ _ _).2 ⟨(t1 ▸ g :), rfl⟩, (h'.on _ _ _).2 ⟨(t2 ▸ g' :), rfl⟩, ?_⟩
    have := v817012 (cm y) t
    rwa [← RingHom.comp_assoc, ← RingHom.comp_assoc, hy] at this
  · rintro ⟨γ, m, y, E, E', b, b', t⟩
    obtain ⟨i, γ, g, rfl⟩ := rep γ m
    rw [w354353, w149260] at b'
    obtain ⟨g, e'⟩ := (h'.on _ _ _).1 (w570223 g b')
    obtain ⟨x₀, w747348, w583709, w462446, w810668⟩ := z.ev A i δ.w797567.le δ'.w797567.le w902116 (hα i).1 ((h.on _ _ _).1 b).1 g
    have r : ∀ k, (ζ ^ k).1 = x₀ (w ^ k) := fun k => by rw [map_pow, w462446, hω]; rfl
    obtain ⟨y₁, c1, rfl, c2⟩ := w606797 (w427383 v x) x₀ (w427383 v x') w747348 w583709 (fun τ => (congrArg _ (τ.2.2 x _ _ b)).trans (r _))
      fun τ => (congrArg _ (τ.2.2 x' _ _ b')).trans (r _)
    refine ⟨(y₁.comp B.subtype).codRestrict v.V fun r => v974137.T.w090660 (w556393.w101995.w110703 fin (y₁.comp B.subtype) v.V.toSubring
      (fun _ m => (sup_le (fun _ ⟨r, e⟩ => e ▸ (congrArg (· ∈ v.V) (v325187 c1 r)).mpr (x r).2) fun _ ⟨r, e⟩ => e ▸
        (congrArg (· ∈ v.V) (v325187 c2 r)).mpr (x' r).2 : j.range ⊔ j'.range ≤ v.V.toSubring.comap (y₁.comp B.subtype)) m) r) v.V fun r => r.2,
      Subtype.ext (w462446.trans hω), RingHom.ext fun r => Subtype.ext (v325187 c1 r), RingHom.ext fun r => Subtype.ext (v325187 c2 r), ?_⟩
    have := v817012 (cm y₁) w810668
    rw [c1, c2] at this
    rw [w728465, ← Matrix.mul_assoc, e'] at t
    exact v745273 (a.fr _ _ _ b).2.1.1 (t.symm.trans (this.trans (congrArg _ ((h.on _ _ _).1 b).2.symm)))
  · have w337815 : ∀ b, d₀ i (μ (inclusion δ.w797567.le ((W.P δ.j).t b))) = if i = b then 1 else 0 := fun b => ((w097175.ext i).1 _).trans (by
      rw [((A.w368920 _).2.1.dt i b).1]; split_ifs <;> simp)
    obtain ⟨d, d1, d2, d3⟩ := dq (a.d i) (d₀ i) (.mk' (fun f => ∑ l, β (d₀ i (μ' (inclusion δ'.w797567.le ((W.P δ'.j).t l)))) * j' (a'.d l f))
      fun f g => by simp [mul_add, Finset.sum_add_distrib]) (fun f g => by
        simp only [AddMonoidHom.mk'_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by simp; ring) (fun b => by
        rw [hd' _ μ' _ b, map_sum, AddMonoidHom.mk'_apply]
        exact Finset.sum_congr rfl fun l _ => (congrArg _ ((congrArg (fun r => (j' r).1) (hd'.eq (φ := ι'.comp δ'.lam)
          (fun b => (congrArg _ (h'.t b).1).symm.trans (a'.dt l b)) b)).trans (v325187 e2 _))).trans (map_mul β _ _).symm)
      (fun o => ⟨w771749 _ n0 o.2.1, w080424 _ _⟩) (fun o => ⟨by simp [w771749 _ n0 o.2.1], w080424 _ _⟩)
      fun b => ⟨w459056 i b, hd.eq (φ := ι.comp δ.lam) (fun b => (congrArg _ (h.t b).1).symm.trans (a.dt i b)) b, hd.eq w337815 b⟩
    replace d3 : ∀ f, d (j' f) = ∑ l, d (j' (a'.t l)) * j' (a'.d l f) := fun f => (d3 f).trans (by
      rw [AddMonoidHom.mk'_apply]
      exact Finset.sum_congr rfl fun l _ => congrArg (· * _) ((d2 _).symm.trans (congrArg d ((v325187 f2 _).trans
        (congrArg (fun r => (j' r).1) (h'.t l).1.symm)))))
    obtain ⟨k₀, t⟩ := w405995 fun l => all (d (j' (a'.t l)))
    obtain ⟨k₁, d', t⟩ := w187344 d k₀ (fun r => d1 r ▸ mul_mem (pow_mem (natCast_mem _ p) _) (j _).2) fun r =>
      (congrArg (_ * · ∈ B) (d3 r)).mpr (by
        rw [Finset.mul_sum]; exact sum_mem fun l _ => mul_assoc (G := Q) _ _ _ ▸ mul_mem (t l) (j' _).2)
    have t' : ∀ f, (p : Q) ^ k₁ * d (j' f) = ∑ l, (d' (j' (a'.t l))).1 * j' (a'.d l f) := fun f => by
      simp only [d3 f, t, Finset.mul_sum, mul_assoc]
    refine ⟨k₁, d', fun f => Subtype.ext ((t _).trans (congrArg _ (d1 f))), fun f => Subtype.ext ((t _).trans ((t' f).trans (by
      simp [mul_comm]))), (v217777 w382967).2 d' (((p : Q) ^ k₁) • d) _ _ t ?_⟩
    convert w785716 (((p : Q) ^ k₁) • d) _ _ (w793843 (ι := Unit) (fun _ => (h.t i).2) (c := fun _ => (p : Q) ^ k₁) fun f =>
      (congrArg _ (d1 f)).trans (Fintype.sum_unique fun _ : Unit => _).symm) (w793843 (fun l => (h'.t l).2) t') fun b => by
        simp [d2, w337815] using 4 <;> ext <;> simp
  obtain ⟨y, rfl⟩ := w428101 u all x (p0 F)
  obtain ⟨i, ε, t⟩ := v236714 z.inj (y.comp β)
  let G := fun l => (pr i).rangeRestrict (μ' (inclusion δ'.w797567.le ⟨_, A.w618466 l⟩))
  have hG : ∀ l, (G l).1 = (W.ζ (α i) (W.i δ'.j))⁻¹ * W.ζ (α i) l := fun l =>
    (v325187 (z.m' i) _).trans ((A.w254677 (hα i).1 _ _).trans (div_eq_inv_mul _ _))
  have r : ∀ l, ε (G l) = y (j' (ι' (δ'.φ ⟨_, A.w618466 l⟩))) := fun l => (v325187 t _).trans (congrArg y (v325187 f2 _))
  replace r : ∀ l, ε (G l) = (y.comp B.subtype) (j' (f l)) * ε (G i₀) := fun l => by
    rw [r, r, ← ((sat D C s K W _ H N A p v P _ _ δ' a' ι' h').2.2.1 (fun l => ⟨_, A.w618466 l⟩) fun _ => rfl).2 i₀ f co l, map_mul]
    exact map_mul y _ _
  obtain ⟨T, hT, g⟩ := w528532 D C s K W _ H N A p v P δ.j _ _ _ G _ (hα i).1 (δ.w797567.le.trans (z.v121055 i).1) hG F O ε
    (fun b m => w139820 t b m ▸ w726451 _) (fun b b' m g => w139820 t b (m ▸ A.w011437 b') ▸ (O.valuation_eq_one_iff _).1
      ((un b' _ m g).map (((y.comp B.subtype).comp j).codRestrict O w726451))) ⟨W.i δ'.j, by
      rw [show G _ = 1 from Subtype.ext ((hG _).trans (inv_mul_cancel₀ (A.w409804 (hα i).1 (A.w096560 _)))), map_one]; exact one_ne_zero⟩
  refine ⟨T, hT, fun l m => ⟨left_ne_zero_of_mul (r l ▸ (g l m).1), fun l' => ?_⟩⟩
  rw [← mul_div_mul_right _ _ (right_ne_zero_of_mul (r l ▸ (g l m).1)), ← r, ← r]
  exact (g l m).2 l'

end w581521.w167885.w358809
