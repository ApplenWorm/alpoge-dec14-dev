import Mathlib
import P.M76958
import P.M64325
import P.M45964
import P.M82450
import P.M77978
import P.M35202
import P.M06560
import P.M75164
import P.M58780
import P.M99357
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w399838.U.v129527
open w581521 w581521.w063846 MvPolynomial Finset w299695.U.w980537
open w299695 (w981314 w042895)
open w056784 (w992178)

theorem w816867 (k x : ℕ) : w299695.w731930 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, w299695.w835149, pow_add]
    have h1 : 2 ^ w299695.w731930 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega

theorem w660211 (R : ℕ) : w299695.E 1 R ≤ ack 6 R := by
  show w299695.w731930 R R ≤ ack 6 R
  exact (w816867 R R).trans ((ack_mono_right 4 (show R + R ≤ ack 2 R by rw [ack_two]; omega)).trans
    (ack_ack_lt_ack_max_add_two 4 2 R).le)

theorem w368905 {A κ : Type} {θ : A → κ → ℂ} {w ω : ℕ} {W : Set A} (h : w299695.U.w980537.w557457 θ w ω W) : w992178 θ w ω W := fun c =>
  let ⟨_, P, p1, p2, ⟨⟨k, w456038, w475049⟩, w042049⟩, w182631⟩ := h c; ⟨P, p2, ⟨⟨k, w456038.trans (Nat.cast_le.1 p1), w475049⟩, w042049⟩, w182631⟩

theorem w915057 {f : ℕ → ℕ} (f1 : Monotone f) (w864189 : ∀ x, w299695.E 1 x ≤ f x) :
    ∀ k y, (fun e => w299695.E 1 (f e))^[k] y ≤ f^[2 * k] y := by
  intro k y
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact (w864189 _).trans (f1 (f1 ih))

theorem w407053 (hX : ∀ (D : w063846) (C : D.v410370), w810138.F.w989219 D.X (w810138.F.w357546 (C.θ 3)) D.X) : w980537 := by
  rintro D C b f hb hr hd f1 w085608 w794211 δ V ⟨𝒢, g1, hV⟩
  have hM : w810138.F.v827334 D.X (C.θ 3) (C.𝒯 3) := (C.base 3 (by norm_num) (by norm_num)).1.model
  have fx : w299695.w409063 := w299695.v817048
  have hb' : w299695.w524132 b := hb
  have hn : Fintype.card (Fin (C.r 3)) ≤ b := by simpa using hr
  have hE := w056784.A.w699329 fx hM (hX D C) (Nat.add_le_add_right hn 2) (w056784.A.w992178.mono hd (Nat.le_add_right b 2))
  have w747348 : (b + 2) ^ w056784.A.w219224 (Fintype.card (Fin (C.r 3))) + 1 ≤ w299695.E 1 b :=
    w299695.w938564 hb' (w299695.Le.add (w299695.Le.pow (w299695.Le.add (.v570375 le_rfl) .v952775)
      (w299695.Le.mul (w299695.Le.pow .v952775 (w299695.Le.mul (w299695.Le.add (.v570375 hn) .v952775) (w299695.Le.add (.v570375 hn) .v952775)))
        (w299695.Le.pow (w299695.Le.add (.v570375 hn) .v952775) .v952775))) .v952775)
  generalize (b + 2) ^ w056784.A.w219224 (Fintype.card (Fin (C.r 3))) = b₀ at hE w747348
  have e : Fin (C.r 3) ≃ Fin (C.r 3) := Equiv.refl _
  have hn' : C.r 3 ≤ b := hr
  have f2 : ∀ x, x ≤ f x := fun x => (lt_ack_right 6 x).le.trans (w085608 x)
  have w864189 : ∀ x, w299695.E 1 x ≤ f x := fun x => (w660211 x).trans (w085608 x)
  have x1 : δ + b ≤ w299695.E 1 (δ + b) := w299695.w633640 1 (δ + b)
  have w838305 : b₀ + 1 ≤ w299695.E 1 (δ + b) := w747348.trans (w299695.w689939 1 (Nat.le_add_left b δ))
  have w277002 : 65536 ≤ b := hb
  generalize hx₀ : w299695.E 1 (δ + b) = x₀ at x1 w838305
  have u := w299695.U.w980537.v952775 (n := C.r 3) hb' hn' f1 f2 (show b ≤ x₀ by omega)
  have sY : ∀ W, w810138.F.w061664 D.X (w810138.F.w357546 (C.θ 3)) D.w060384 V W → W ⊆ D.X := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q w087246 w105579 w358612 using fun W (h : w810138.F.w061664 D.X (w810138.F.w357546 (C.θ 3)) D.w060384 V W) => w299695.U.w980537.v439092 fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f d → 1 ≤ d →
      (∀ W, w810138.F.w061664 D.X (w810138.F.w357546 (C.θ 3)) D.w060384 V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin (C.r 3)) ℂ), Fs.card ≤ f d ∧ (∀ F ∈ Fs, w510821.w662836 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f d)
        univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | w810138.F.w061664 D.X (w810138.F.w357546 (C.θ 3)) D.w060384 V W}, p < r → ∃ F ∈ Fs, F ∈ r :=
    fun {d p} G a1 a2 a3 w560602 =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, w560602 W h l⟩⟩
  obtain ⟨t1, t2, w823203⟩ := w510821.w423606 (w510821.w091492 w510821.w175995 w510821.w452618) (C.r 3) x₀ ⊤ f
    (q '' {W | w810138.F.w061664 D.X (w810138.F.w357546 (C.θ 3)) D.w060384 V W}) (by omega) (by omega) f1 f2 (Set.forall_mem_image.2 w087246)
    fun d p hd hp hR => by
      by_cases ex : ∃ W, w810138.F.w061664 D.X (w810138.F.w357546 (C.θ 3)) D.w060384 V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, w247127, w187560⟩ := ex
      obtain ⟨τ, hτ⟩ := w247127.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := w299695.U.w980537.v272779 fx hM hE (show b₀ + 1 ≤ d by omega) e hp hR hτ (sY _ w247127 hτ) w187560.le
        (w358612 _ w247127)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (w105579 W h) (w358612 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, w456038, w475049⟩, -⟩, ⟨σ, s1, s2⟩, w624511⟩ := w794211 d V' v1 (w368905 v3)
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k w475049).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (w475049.totalDegree_le.trans w456038)) (by omega) fun W h l => (w358612 W h Θ k w475049).2 ?_
        have c1 : W ⊆ V' := w299695.U.w980537.w612424 v1.1 h.1.1 fun Q k a b => (w358612 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine w624511 W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (w299695.U.w980537.w741303 (w105579 W h) (w358612 W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, w475049⟩, -⟩ := g1 P a
        exact (v2 P k w475049).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, w456038, w475049⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (w475049.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (w358612 W h P k w475049).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, w810138.F.w989219 D.X (w810138.F.w357546 (C.θ 3)) W → w810138.F.w989219 D.X (w810138.F.w357546 (C.θ 3)) W' →
      w299695.U.w980537.v753664 (C.θ 3) e r W → w299695.U.w980537.v753664 (C.θ 3) e r W' → W = W' := fun a b c d =>
    (w299695.U.w980537.w612424 b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (w299695.U.w980537.w612424 a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | w810138.F.w061664 D.X (w810138.F.w357546 (C.θ 3)) D.w060384 V W} := fun W h W' h' z =>
    eq h.1 h'.1 (w358612 W h) (z ▸ w358612 W' h')
  have w780697 : x₀ ≤ (fun e => w299695.E 1 (f e))^[b + 2] x₀ :=
    Function.monotone_iterate_of_id_le (f := fun e => w299695.E 1 (f e))
    (fun e => (f2 e).trans (w299695.w633640 1 _)) (Nat.zero_le (b + 2)) x₀
  have w991243 : (fun e => w299695.E 1 (f e))^[b + 2] x₀ ≤ f^[3 * b + 9] (δ + b) := by
    have h4 : x₀ ≤ f (δ + b) := by rw [← hx₀]; exact w864189 _
    refine ((w915057 f1 w864189 (b + 2) x₀).trans ((f1.iterate _) h4)).trans ?_
    rw [← Function.iterate_succ_apply f]
    exact Function.monotone_iterate_of_id_le f2 (by omega) (δ + b)
  generalize w976298 : (fun e => w299695.E 1 (f e))^[b + 2] x₀ = ω at u w780697 w991243
  refine ⟨t1.of_finite_image inj, ?_, fun W h => ?_⟩
  · have := (inj.ncard_image.ge.trans t2).trans (u.trans w991243)
    exact_mod_cast this
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := w299695.U.w980537.v272779 fx hM hE (show b₀ + 1 ≤ ω by omega) e (w087246 W h) (w510821.R.w744359
    ((Nat.le_self_pow (by positivity) _).trans u) (w823203 _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (w358612 W h)
  · exact absurd (a3 _ W (sY W h) (w105579 W h) (w358612 W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (w358612 W h) v2
    intro c
    obtain ⟨e', P, p1, p2, w042049, w182631⟩ := v3 c
    exact ⟨e', P, p1.trans (by exact_mod_cast w991243), p2, w042049, w182631⟩

theorem w280054 (al : w581521.w655437) (lv : w581521.F.w249175) (D : w063846) (C : D.v410370) :
    w810138.F.w989219 D.X (w810138.F.w357546 (C.θ 3)) D.X := by
  obtain ⟨B, -⟩ := C.base 3 (by norm_num) (by norm_num)
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : w059429 (D.w499190 3) (D.v460018 ⊤ D.y₀) = D.X := by
    refine Set.Subset.antisymm ?_ fun x h => w581521.v286093.w828154 _ _ ⟨h, w581521.L.w889875⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    exact w581521.v286093.w688049 (((lv D 3).1 γ).1 a).1 b.1
  have h := (al D 3 _ _ _ (by norm_num) (by norm_num) B ⊤ D.y₀
    (w581521.L.w115923 ⟨x0, fun _ _ _ _ => trivial, w581521.L.w889875⟩)).1
  rwa [e] at h

theorem w242736 (al : w581521.w655437) (lv : w581521.F.w249175) : w980537 := w407053 (w280054 al lv)

end w399838.U.v129527
