import P.M68252
import P.M56581
set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w544509
open Matrix MvPolynomial NumberField w581521.w933418 Subring w128585 Filter Topology IsLocalRing
open w704916 (v463352 w544874 w915899 w265173)
open w399838.C (w892023 w495851 w901829 w294455 w236255)
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {j : Fin W.n} {l N : ℕ} {H : w692049.w555103 s.N l} (A : W.w706838 H N)
include A
theorem w348501 (w107538 : w951829) (w278648 : w877933) (imp : w490219) (pt : v441779) (conn : w704916.w911734) {R : Type} [CommRing R] [IsDomain R] {φ : W.S j →+* R} {g}
    (e : φ.Etale) (i : v463352 (W.P j) W.𝒬 φ g) (q : Ideal R) (k : q.IsPrime) {R₀ n : ℕ} {υ : Fin n → R} {ζ : 𝓞 K} (w617143 : w892023 R₀ ζ)
    (w020316 : ∀ b, ((W.P j).t b).1 ∈ Set.range (W.f (W.i j))) {ρ : Option (Fin (C.r 3)) → W.S j}
    (w209388 : ∀ i, (ρ i).1 = i.elim (W.κ ζ) (W.f (W.i j))) (w574720 : w495851 R₀ υ) (w251368 : ∀ i, w901829 R₀ υ (φ (ρ i)))
    (w640571 : ∀ b d a, (∀ k, d (φ ((W.P j).t k)) = if b = k then 1 else 0) → w915899 (W.P j) φ g d a →
      (∀ i, w901829 R₀ υ (d (υ i))) ∧ ∀ i, w901829 R₀ υ (a i)) :
    ∃ (a : w132440 C s K N) (φ' : _) (g' : _), (W.w583043 a j φ' g' ∧ w294455 R₀ a) ∧ ∃ q' : Ideal a.R, q'.IsPrime ∧ q'.comap φ' = q.comap φ := by
  obtain ⟨e0, ok, un, -, e1⟩ := A.w368920 j
  have w337609 := ((w278648 _ _ _ e0).2.2.2.1 R φ).1.2 e
  obtain ⟨⟨d, du⟩, d1⟩ := w107538 _ _ _ w337609
  obtain ⟨c1, c2, w915672⟩ := conn s _ R _ φ ok (w805030 un φ) g i.1
  choose a ha using fun b => (c1 (d b) (((w107538 _ _ _ e0).2 _ fun i j => (ok.dt i j).1).2 R φ
    ((d b).toLinearMap.toAddMonoidHom.comp φ.toAddMonoidHom) fun x y => (congrArg (d b) (map_mul φ x y)).trans
      (((d b).leibniz _ _).trans (congrArg _ (mul_comm _ _))))).exists
  have p1 := (pt D C s K W l H N A j).2.1
  have e2 := RingHom.Etale.stableUnderComposition _ _ (e1 (W.κ.codRestrict _ A.w011437) fun _ => rfl) e
  rw [comp_eval₂Hom] at e2
  refine ⟨{
    R := R, dom := inferInstance, o := φ.comp (W.κ.codRestrict _ A.w011437), t := φ ∘ (W.P j).t, d := d, dt := du, A := a
    un := map_natCast φ N ▸ (IsUnit.of_mul_eq_one (a := (N : W.S j)) ⟨_, (A.w842204.1 le_rfl).2.1⟩
      (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))).map φ
    w368920 := e2
    w642268 := fun b b' => congrFun (c2 _ _ _ _ (ha b) (ha b') ((d1 d du).1 b b'))
    w076561 := w915672 d a ha (by rw [show (of fun i k => d i (φ ((W.P j).t k))) = 1 from Matrix.ext du, det_one]; exact isUnit_one)
    i := W.i j, f := fun l => φ ⟨_, A.w618466 l⟩, eta := v066965 A w278648 e rfl
    w662836 := fun x y E => W.w300491 y (x.comp φ) ∧ E = g.map x * W.E j y
    w344779 := (A.w984460 j).imp fun T u => ⟨u.1, fun l m => (u.2 l (.inr m)).elim fun P q => (IsUnit.of_mul_eq_one
      (⟨_, v132512 A.w011437 A.w618466 P⟩ * ⟨_, (A.w842204.1 le_rfl).2.2⟩) (Subtype.ext ((mul_assoc _ _ _).symm.trans ((congrArg (· * (W.h (W.i j) j 1)⁻¹)
        (show W.f (W.i j) l * eval₂ W.κ (W.f (W.i j)) P = W.h (W.i j) j 1 by rw [w128585.h, q, eval₂_mul, eval₂_X] <;> rfl)).trans
        (mul_inv_cancel₀ (A.gen j).2.1))))).map φ⟩
    all := fun x => ⟨fun ⟨y, _, u, _⟩ c => (p1 _).1.1 ⟨y, u⟩ ⟨_, A.w011437 c⟩ c rfl, fun u =>
      ((p1 (x.comp φ)).1.2 fun b c k => (Subtype.ext k : b = ⟨_, A.w011437 c⟩) ▸ u c).imp fun _ k => ⟨_, k, rfl⟩⟩
    fr := ?_
    w513605 := ?_ }, φ, g, ⟨⟨⟨e, i⟩, fun b => ⟨rfl, ha b⟩, fun _ _ _ => Iff.rfl⟩, n, υ, ζ, w574720, w617143,
      (congrArg (fun r => w901829 R₀ υ (φ r)) (Subtype.ext (w209388 none))).mp (w251368 none),
      fun l => (congrArg (fun r => w901829 R₀ υ (φ r)) (Subtype.ext (w209388 (some l)))).mp (w251368 (some l)),
      fun b => ⟨(w020316 b).imp fun _ h => congrArg φ (Subtype.ext h), w640571 b _ _ (du b) (ha b)⟩⟩, q, k, rfl⟩
  · rintro x y _ ⟨u, rfl⟩
    obtain ⟨-, f1, f2⟩ := A.fr j y _ u
    have t := A.w889826 u.v509008 u.le
    refine ⟨u.v509008, (f1 _ (v187437 i x)).1, fun l => (eq_div_iff t).1 ((u ⟨_, A.w618466 l⟩).v584265 (A.w674406 u.v509008 t l)), fun y' E' => ⟨?_, ?_⟩⟩
    · rintro ⟨u', rfl⟩
      obtain ⟨γ, m, rfl⟩ := ((p1 _).2 y y' u).1 u'
      exact ⟨γ, m, rfl, by rw [Matrix.mul_assoc, f2 γ m]⟩
    rintro ⟨γ, m, rfl, k⟩
    refine ⟨((p1 _).2 y _ u).2 ⟨γ, m, rfl⟩, ?_⟩
    have := congrArg (· * γ⁻¹.1.map (Int.cast : ℤ → ℂ)) k
    simpa only [← f2 γ m, Matrix.mul_assoc, show γ.1.map (Int.cast : ℤ → ℂ) * γ⁻¹.1.map Int.cast = 1 from (L.w619373 γ).1,
      Matrix.mul_one] using this
  rintro x _ _ w ⟨u, rfl⟩ r rfl
  obtain ⟨ξ, rfl, h⟩ := w513605 A w107538 imp e w337609 du ha u r
  exact ⟨ξ, fun z => g.map (ξ z) * W.E j (w z), rfl, rfl, h.mono fun z h => ⟨⟨h.1, rfl⟩, h.2⟩⟩
omit A

theorem w000897 (w511153 : w696546) (w107538 : w951829) (w278648 : w877933) (imp : w490219) (w841737 : w594407) (pt : v441779) (reg : w672629) (w043961 : w749992)
    (conn : w704916.w911734) : w236255 := fun D C s K W l H N A R₀ ⟨_, ζ, w617143, z⟩ G => by
  have k : ∀ j (𝔪 : MaximalSpectrum (W.S j)), ∃ (a : w132440 C s K N) (φ : _) (g : _), (W.w583043 a j φ g ∧ w294455 R₀ a) ∧
      ∃ q : Ideal a.R, q.IsPrime ∧ q.comap φ = 𝔪.asIdeal := fun j 𝔪 => by
    obtain ⟨w020316, ρ, w209388, sl⟩ := z j
    obtain ⟨U, _, _, ι, g, n, υ, q, -, a, b, c, e, w574720, w251368, w640571⟩ := sl 𝔪.asIdeal 𝔪.isMaximal
      (by rw [Nat.cast_one]; exact (Ideal.ne_top_iff_one _).1 𝔪.isMaximal.ne_top)
    exact e ▸ w348501 A w107538 w278648 imp pt conn a b q c w617143 w020316 w209388 w574720 w251368 w640571
  choose a φ g h1 h2 using k
  choose E hE using fun j => (w511153 _ _ (fun 𝔪 => (a j 𝔪).R) (φ j) fun 𝔪 => (h1 j 𝔪).1.w368920.1).2 ⊥ fun 𝔪 m _ => ⟨⟨𝔪, m⟩, h2 j _⟩
  obtain ⟨𝒢, pr, ok⟩ : ∃ 𝒢, (∀ g ∈ 𝒢, w294455 R₀ g) ∧ W.w369261 N 𝒢 := ⟨⋃ j, a j '' E j, fun _ m =>
    (Set.mem_iUnion.1 m).elim fun j ⟨𝔪, _, e⟩ => e ▸ (h1 j 𝔪).2, Set.finite_iUnion fun j => (E j).finite_toSet.image _, fun _ m =>
    (Set.mem_iUnion.1 m).imp fun j ⟨𝔪, _, e⟩ => e ▸ ⟨_, _, (h1 j 𝔪).1⟩, fun j k _ _ x => by
      obtain ⟨𝔪, m, y, e⟩ := hE j k x fun _ z => (congrArg x z).trans x.map_zero
      exact ⟨_, Set.mem_iUnion.2 ⟨j, 𝔪, m, rfl⟩, _, _, y, (h1 j 𝔪).1, e⟩⟩
  clear hE E h1 h2 g φ a
  refine ⟨𝒢, ok, ⟨⟨ok.1, A.fin.1, A.fin.2.1⟩, fun y m => ?_, fun p p1 n v y ⟨i, m, t, r, T, hT, u⟩ => ?_,
    fun a ha a' ha' σ d α β x x' y y' E E' F F' u u' c f h m m' w265582 w802905 w538570 w179563 w413218 e => ?_,
    fun p p1 n v d al a ha a' ha' α x x' y E E' c h w802905 w538570 r r' e => ?_⟩, pr⟩
  · obtain ⟨i, t⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
    obtain ⟨T, hT, u⟩ := (C.base 3 three_pos dvd_rfl).1.model.w344779 y m
    obtain ⟨j, k⟩ := v738330 ⊤ A (w819279 (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')) m t (fun _ => trivial) hT fun l h =>
      w819279 (div_ne_zero (Finset.prod_ne_zero_iff.1 u l h) t)
    have := w809121 m (show W.S j ≤ W.L y from fun _ u => ((w529505 m).1 (k u)).elim fun _ h => h.2.v509008)
    obtain ⟨a, ha, φ, g, x, b, e⟩ := ok.2.2 j ℂ _
    exact ⟨a, ha, x, _, (b.on _ _ _).2 ⟨e ▸ this, rfl⟩⟩
  · obtain ⟨j, k⟩ := v738330 v.V A (w798162 _ p1 n v.lt) m t r hT u
    obtain ⟨ε, q⟩ := w051149 v fun _ u => (w529505 m).1 (k u)
    have := w511066 v.V
    obtain ⟨a, ha, φ, g, x, b, e⟩ := ok.2.2 j _ ((residue v.V).comp ε)
    obtain ⟨x, ⟨rfl, -⟩, -⟩ := (w841737 _ _ φ b.w368920.1).1 v.V ε x e
    exact ⟨a, ha, w427383 v x, _, (b.on _ _ _).2 ⟨q, rfl⟩, fun r => (x r).2⟩
  all_goals
    obtain ⟨j, φ, g, b⟩ := ok.2.1 a ha
    obtain ⟨j', φ', g', b'⟩ := ok.2.1 a' ha'
    obtain ⟨w247127, rfl⟩ := (b.on _ _ _).1 w802905
    obtain ⟨w187560, rfl⟩ := (b'.on _ _ _).1 w538570
  · rw [((b.on _ _ _).1 w179563).2, ((b'.on _ _ _).1 w413218).2]
    exact (w043961 D C s K W l H N A j j' σ d α β y y' u u' f h m m' w265582).2.2.2 _ _ c w247127.le w187560.le e
  obtain ⟨c₀, q, q'⟩ := (A.hk j j' d α h).2 y w247127.v509008 w247127.le w187560.le
  rw [Matrix.mul_assoc, q', ← Matrix.mul_assoc, ← Matrix.mul_assoc] at e
  obtain ⟨g₁, g1⟩ := b.w368920.2.1.1.exists_right_inv
  rw [← mul_one c, ← map_one x.mapMatrix, ← g1, map_mul, ← mul_assoc, RingHom.mapMatrix_apply, ← w483260 A w247127.v509008 w247127.le e]
  simp only [Matrix.mul_apply]
  have le : W.S j ⊔ W.pS α (W.S j') ⊔ w220534 W.F v.V.toSubring ≤ W.w503246 y v.V.toSubring :=
    sup_le (sup_le (fun z u => (w529505 w247127.v509008).2 ⟨_, r _, w247127 ⟨z, u⟩⟩) (by
      rintro _ ⟨z, u, rfl⟩
      exact (w529505 w247127.v509008).2 ⟨_, r' _, (A.pull d α h y w247127.v509008 _ _).2 (w187560 ⟨z, u⟩)⟩))
      (w647731 fun c h => (w529505 w247127.v509008).2 ⟨_, h, A.w688498 w247127.v509008 c⟩)
  exact fun i k => sum_mem fun a _ => mul_mem (sum_mem fun b _ => mul_mem (r' _) ((q b a).int (fun _ u => (w529505 w247127.v509008).1 (le u))
    ((((reg D C s K W l H N A j j').2.2 d α h).2 _ (G p p1 n v d al)).1 b a).2.2)) (r _)
end w581521.w167885.w544509
