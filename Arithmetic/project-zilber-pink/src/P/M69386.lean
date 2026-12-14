import P.M51343

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.R
open w556393.E IsLocalRing Polynomial
open Ideal.Quotient (mk mk_surjective)

variable {p n : ℕ} {R S B : Type} [CommRing R] [CommRing S] [CommRing B] {t : Fin n → R} {ι : R →+* S} {d : Fin n → Derivation ℤ S S}
theorem w294019 (h : w957932 t) (i : v463352 p ι) (hd : w015127 d (ι ∘ t)) (b : IsHausdorff (I p B) B) {θ : S →+* B} {δ : S →+ B} (l : w084172 θ δ) (a : S) :
    δ a = ∑ j, δ (ι (t j)) * θ (d j a) := by
  let D : S →+ B := δ - .mk' (fun a => ∑ j, δ (ι (t j)) * θ (d j a)) (by simp [mul_add, Finset.sum_add_distrib])
  obtain ⟨d0, h0⟩ := (w107538 n R t h).1
  refine sub_eq_zero.1 (w684590 i.1 b pm D (fun z => (v113546 h h0 (φ := θ.comp ι) (δ := D.comp ι.toAddMonoidHom) (fun x y => ?_) z).trans ?_) a)
  · simp [D, l _ _, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_sub, mul_comm, mul_left_comm]; ring
  · simp [D, show ∀ i j, d i (ι (t j)) = _ from hd, apply_ite θ]
theorem w562122 (c : w145145 p S) (δ : Derivation ℤ S S) {q : ℕ} {τ : S} (a : p ∣ q) (e : τ ^ q = τ) : δ τ = 0 := by
  obtain ⟨k, rfl⟩ := a
  have := δ.leibniz_pow τ (p * k)
  rw [e] at this
  exact (v791575 c (x := 1 - (p * k) • τ ^ (p * k - 1)) (by simp [v918797 (pm (A := S))])).mul_right_eq_zero.1 (by
    simp at this ⊢; linear_combination this)
theorem w684624 {V : ValuationSubring ℂ} (hp : p.Prime) (w573381 : V.valuation p < 1) (v : w145145 p V) (g : w265480 p t) (c : w544874 p S) (i : v463352 p ι)
    (hd : w015127 d (ι ∘ t)) (x : S →+* V) {s : S} (s1 : ∀ j, d j s = 0) (s2 : residue V (x s) = 0) : (p : S) ∣ s := by_contra fun z => by
  obtain ⟨h, -, _⟩ := g
  have := w900494 i
  have := w112356 (V := V)
  have := w899692 hp
  let := Ideal.Quotient.field (I p ℤ)
  obtain ⟨f, f1, w, f2⟩ := v784864 (w807640.1 (show w862183 p (ev (ι ∘ t)) from w888505 ι t ▸ (w420786 h).comp i.w368920)) (mt v708161.1 z)
  obtain ⟨a, ha⟩ := v236714 (mk (I p ℤ)) mk_surjective (Int.castRingHom (ResidueField V)) fun r q => zero_dvd_iff.1 (w794211 w573381 ▸ w269440 _ (v708161.1 q))
  refine f1 (MvPolynomial.map_injective a a.injective (MvPolynomial.funext fun u => ?_ : f.map a = MvPolynomial.map a 0) ▸ map_zero _)
  obtain ⟨f, rfl⟩ := MvPolynomial.map_surjective _ (mk_surjective (I := I p ℤ)) f
  obtain ⟨w, rfl⟩ := mk_surjective w
  obtain ⟨w', e⟩ := w051981.1 ((w393795 f).symm.trans f2)
  choose u' hu using fun j => residue_surjective (u j)
  let P : Fin n → V[X] := fun j => C (x (ι (t j))) + C (u' j - x (ι (t j))) * X
  have k : w145145 p (PowerSeries V) := w364089 (.refl _) v
  obtain ⟨θ, t1, t2⟩ := w885412 h (coeToPowerSeries.ringHom.comp (ev P)) (x.comp ι) (w200383 (by simp [P]))
  obtain ⟨θ, rfl, -⟩ := v973109 c.1 i k pm θ
  have : θ s = .C (x s) := PowerSeries.derivative.ext ((w294019 h i hd k.toIsHausdorff (θ := θ) (δ := (PowerSeries.derivative (R := V)).toAddMonoidHom.comp
    θ.toAddMonoidHom) (fun a b => by simp [mul_comm]) s).trans (by simp [s1]))
    (DFunLike.congr_fun (w855606 i.1 v.toIsHausdorff pm (g := PowerSeries.constantCoeff.comp θ) (RingHom.ext t1)) s)
  have e := congrArg (PowerSeries.map (residue V) ∘ θ) (eq_add_of_sub_eq e)
  simp only [Function.comp_apply, map_add, map_mul, this, PowerSeries.map_C, s2, map_natCast, map_zero, zero_mul, add_zero] at e
  rw [← map_natCast PowerSeries.C, w794211 w573381, map_zero, zero_mul, ← ev, ← w888505, show θ ((ι.comp (ev t)) f) = _ from DFunLike.congr_fun t2 f] at e
  rw [MvPolynomial.map_map, ha, MvPolynomial.eval_map, map_zero, map_zero]
  exact (DFunLike.congr_fun (w200383 (g := ev u) (g' := (evalRingHom 1).comp ((mapRingHom (residue V)).comp (ev P))) (by simp [P, hu])) f).trans
    ((congrArg (eval 1) (coe_eq_zero_iff.1 (polynomial_map_coe.trans e))).trans eval_zero)
theorem w168878 : w108170 := fun p V n R _ t hp w573381 v g S A _ _ ι d W j c hd a _ hW => by
  obtain ⟨c, i⟩ := w538806.1 c
  have := g.2.2
  have := w900494 i
  refine ⟨fun ζ => ?_, fun x x' e r l => (w342194 hp g c i).1 V (x.comp (Subring.subtype _)) (x'.comp (Subring.subtype _)) v.toIsHausdorff
    (fun q τ b u => ?_) ⟨r, l⟩⟩
  swap
  · replace u : τ.1 ^ q = τ := congrArg Subtype.val u
    have w := fun x => hW x τ fun _ => w562122 c.2 _ b u
    have k : ∀ x : S →+* V, (⟨_, w x⟩ : W) ^ q = ⟨_, w x⟩ := fun x => Subtype.ext ((map_pow x _ q).symm.trans (congrArg x u))
    exact congrArg Subtype.val (w095820 b (k x) (k x') ((mk (I p A)).comp j) (v918797 pm) (congrArg (mk _) (e τ τ.2 _ _ rfl rfl)))
  let K : Subring S :=
    { carrier := {r | ∀ i, d i r = 0}, mul_mem' a b i := by simp [a i, b i], one_mem' i := by simp, add_mem' a b i := by simp [a i, b i]
      zero_mem' i := by simp, neg_mem' a i := by simp [a i] }
  obtain ⟨x, -, -, N, l, e⟩ := w421220 hp w573381 g (r := 1) (mt v708161.2 one_ne_zero)
  obtain ⟨x, rfl, -⟩ := v973109 c.1 i v pm x
  obtain ⟨w456038, w475049⟩ := w537204 hp (w888505 ι t ▸ (w420786 g.1).comp i.w368920) c K
    (fun r m i => c.1.1.mul_left_eq_zero_iff.1 (by simpa using m i))
    (fun r m => ⟨_, (v730958 l).isPrimitive, w684624 hp w573381 v g c i hd x (fun i => by simp [show d i r = 0 from m i]) (by
      obtain ⟨z, w, rfl⟩ := i.1 r
      simpa [w794211 w573381, sub_eq_zero] using e z)⟩) fun q τ b _ u _ => w562122 c.2 _ b u
  let J (y : S →+* V) : K →+* A := j.comp ((y.comp K.subtype).codRestrict W fun r => hW y r r.2)
  obtain ⟨m, f⟩ := w475049 _ ((mk (I p A)).comp (J x)) (((mk _).comp ζ).comp K.subtype) (v918797 pm)
  have := Fact.mk hp
  have := (CharP.charP_iff_prime_eq_zero hp).2 (v918797 (pm (A := S)))
  obtain ⟨Φ, b, -⟩ := w289478 g.1 (mk (I p S)) mk_surjective ((I p S).mk_ker.symm ▸ c.2) (ev fun i => ι (t i) ^ p ^ m)
    (((iterateFrobenius _ p m).comp (mk _)).comp ι) (w200383 (by simp [iterateFrobenius_def]))
  obtain ⟨Φ, rfl, -⟩ := v973109 c.1 i c.2 pm Φ
  replace b := DFunLike.congr_fun (w855606 i.1 (IsHausdorff.bot _) (v918797 pm) (g := (mk _).comp Φ) (RingHom.ext b))
  refine ⟨x.comp Φ, fun r m => ⟨_, rfl, w456038 A (ζ.comp K.subtype) (J (x.comp Φ)) a.toIsHausdorff (fun q τ s u => w797051 a s
    (by rw [← map_pow, u]) (by rw [← map_pow, u]) ((f τ).trans ?_)) ⟨r, m⟩⟩⟩
  replace u : τ.1 ^ q = τ := congrArg Subtype.val u
  rw [← map_pow]
  exact congrArg ((mk _).comp j) (Subtype.ext (congrArg x (w797051 c.2 s (by rw [← map_pow, u]) (by rw [pow_right_comm, u]) (b τ)).symm))

end w581521.w167885.R
