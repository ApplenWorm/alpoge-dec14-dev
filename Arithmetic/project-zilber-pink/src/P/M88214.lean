import P.M81382

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.v458626
open Matrix MvPolynomial NumberField w581521.w933418 w128585 IsLocalRing
open Subring (inclusion)
open w704916 (v463352 w915899)
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {l N : ℕ} {H : w692049.w555103 s.N l} {p : ℕ} [hp : Fact p.Prime] {v : v921748 p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.w704127 v M R} {δ' : W.w704127 v M' R'} {a : w289150 v C s M} {b : w289150 v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : w295602 D.n ℝ} {α : w427199 D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem w548892 (w278648 : w877933) (w619158 : w942839) (w841737 : w594407) (w511153 : w696546) (w453864 : w340091) : w570065 := by
  intro D C s K W l H N A p hp v P r m c 𝔱 den M cp a ⟨R, _, δ, ι, h⟩ U hU x y hy E n b g t u
  haveI := w836694 v.V
  choose g₀ e₀ using fun l => h.cp.2.2.1 (g l)
  have w398963 : ∀ z : a.R →+* v.V, IsUnit (∑ l, b l * z (g l)) ↔ ∑ l, residue _ (b l) * residue _ (z (ι (g₀ l))) ≠ 0 := fun z => by
    simp only [← residue_ne_zero_iff_isUnit, map_sum, map_mul, fun l => w291323 (w102785 z (e₀ l))]
  have t := w373776 h t
  have w368920 := w270689 A w278648 δ
  obtain ⟨Q, _, η, η', cm, -, e, -, un, -⟩ := w453864 δ.S (MvPolynomial (Fin n) δ.S) R MvPolynomial.C δ.lam
  have w744206 : ∀ (ζ : Q →+* ResidueField v.V) (z : a.R →+* v.V) (ε : δ.S →+* v.V), ζ.comp η = (residue _).comp (eval₂Hom ε b) →
      ζ.comp η' = (residue _).comp (z.comp ι) → (ζ (∑ l, η (X l) * η' (g₀ l)) ≠ 0 ↔ IsUnit (∑ l, b l * z (g l))) := fun ζ z ε e e' => by
    have e : ∀ q, ζ (η q) = _ := RingHom.congr_fun e
    have e' : ∀ q, ζ (η' q) = _ := RingHom.congr_fun e'
    simp only [w398963, map_sum, map_mul, e, e', RingHom.comp_apply, eval₂Hom_X']
  obtain ⟨ζ, w617143, w020316⟩ := un _ ((residue _).comp (eval₂Hom ((x.comp ι).comp δ.lam) b)) ((residue _).comp (x.comp ι))
    (RingHom.ext fun q => congrArg (residue v.V) (eval₂Hom_C _ _ q))
  obtain ⟨β, w747348, w583709⟩ := (w511153 _ Unit (fun _ => Q) (fun _ => η) fun _ => e w368920).1 () _ (RingHom.ker ζ) (RingHom.ker_isPrime ζ)
    ((w744206 ζ x _ w617143 w020316).2 u)
  obtain ⟨lv, le, k, w429742, w450000, w492569, op⟩ := δ.w797567.w955998
  have w044747 : k ∈ W.B v.V.toSubring (3 * M) (W.i δ.j) :=
    (op 1 (one_mem _)).elim fun n u => ⟨w429742, IsIntegral.of_pow n.succ_pos (mul_one (k ^ (n + 1)) ▸ u)⟩
  obtain ⟨G, w370870, w275468⟩ := P.w222038 _ _ lv k w044747
  have ch : ∀ {y} {ε : δ.S →+* v.V}, W.w300491 y (w427383 v ε) → w151962 v C (W.i δ.j) y := fun t => A.v157470 (ε := RingHom.comp _ (inclusion δ.w797567.le)) (t.v163401 δ.w797567.le)
  have key : ∃ (n : ℕ) (f : _), w488775 v C (3 * M) (W.i δ.j) f ∧ ∀ y (ε : δ.S →+* v.V), W.w300491 y (w427383 v ε) → f y = G y ^ n * eval₂Hom ε b β := by
    clear w747348 w583709
    induction β using MvPolynomial.induction_on with
    | C q =>
      obtain ⟨n, u⟩ := op q q.2
      obtain ⟨f, B, e⟩ := P.w222038 _ _ lv _ ⟨mul_mem (pow_mem w429742 _) (le q.2), u⟩
      exact ⟨n + 1, f, B, fun y ε t => by
        rw [eval₂Hom_C]; exact (e y t.v509008 (ch t).2.1).v584265 (((w275468 y t.v509008 (ch t).2.1).pow _).mul (t q))⟩
    | add q q' i i' =>
      obtain ⟨n, f, B, e⟩ := i
      obtain ⟨n', f', B', e'⟩ := i'
      exact ⟨n + n', _, (w790466 (w790466 B (w788416 w370870 n')).2 (w790466 B' (w788416 w370870 n)).2).1, fun y ε t => by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, e y ε t, e' y ε t, map_add]; push_cast; ring⟩
    | mul_X q l i =>
      obtain ⟨n, f, B, e⟩ := i
      exact ⟨n, _, (w790466 B (w198556 (b l))).2, fun y ε t => by
        simp only [Pi.mul_apply, e y ε t, map_mul, eval₂Hom_X']; push_cast; ring⟩
  obtain ⟨n', f, w439279, w351783⟩ := key
  have w223984 : ∃ y ∈ D.v460018 U c, w151962 v C (W.i δ.j) y ∧ v.V.valuation ((f * G) y) = 1 := by
    have c := ch (ε := (x.comp ι).comp δ.lam) t
    obtain ⟨z, w170666, w337609⟩ := (w529505 c.1).1 (w643039 (w138496 A c w044747.2) (w768119 (sup_le (w523370 (ε := (x.comp ι).comp δ.lam) t) (w952089 A c.1)) w492569))
    have g1 := v863990 (w370870.1 y c) w170666 (by rw [((w275468 y c.1 c.2.1).mul w337609).v584265 (mul_inv_cancel₀ w450000 ▸ w328476 c.1), map_one])
    refine ⟨y, hy, c, ?_⟩
    rw [Pi.mul_apply, w351783 y ((x.comp ι).comp δ.lam) t, map_mul, map_mul, map_pow, g1, w422235.1 fun w => w747348 ((RingHom.congr_fun w617143 β).trans w)]
    simp
  have w126738 := (w790466 w439279 w370870).2
  obtain ⟨j, α, a1, a2, a3, w560602, c', w⟩ := den M cp U hU _ _ _ w126738 w126738 (fun _ => rfl) w223984 w223984
  have w := v863990 (w126738.1 _ c') (w126738.1 _ c') w
  have g1 := v863990 (w370870.1 _ c') (w439279.1 _ c') (mul_comm (f _) _ ▸ w)
  obtain ⟨ε, t'⟩ := w051149 (S := δ.S) v fun q u => (op q u).elim fun _ u => (w529505 c'.1).1 (w607815 w450000 ((w529505 c'.1).2
    ⟨_, (v.V.valuation_le_one_iff _).1 (by rw [map_inv₀, g1, inv_one]), A.v308409 (w275468 _ c'.1 c'.2.1) fun e => by simp [e] at g1⟩) (w138496 A c' u))
  obtain ⟨ζ', w209388, w574720⟩ := w583709 _ ((residue _).comp (eval₂Hom ε b)) (w422235.2 (by
    simpa only [Pi.mul_apply, w351783 _ ε t', map_mul, map_pow, g1, one_pow, one_mul, mul_one] using w))
  obtain ⟨x₁, ⟨rfl, w251368⟩, -⟩ := (w841737 _ _ _ w368920).1 v.V ε (ζ'.comp η') (by
    rw [RingHom.comp_assoc, ← cm, ← RingHom.comp_assoc, w209388]; exact RingHom.ext fun q => congrArg (residue v.V) (eval₂Hom_C _ _ q))
  obtain ⟨x', rfl, E', o⟩ := on w619158 P h (x₀ := x₁) t'
  exact ⟨α, x', E', ⟨⟨j, a1⟩, a2, a3, w560602⟩, o, (w744206 ζ' x' _ w209388 w251368.symm).1 w574720⟩

end w581521.w167885.v458626
