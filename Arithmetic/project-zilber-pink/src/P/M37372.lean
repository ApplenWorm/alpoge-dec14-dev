import P.M44305
import P.M72322

set_option autoImplicit false
noncomputable section
namespace w837530.w678882
open w810138 MvPolynomial Finset w056784 w299695 w299695.U.w980537
open w228282.w018871 (w398810)
variable {P κ : Type} [Fintype κ] {Y : Set P} {θ : P → κ → ℂ} {𝒯 : Finset (Finset κ)} {w060384 : Set P → Prop} {V : Set P}

def w681331 : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 w060384 b f, F.v827334 X θ 𝒯 → F.w989219 X (F.w357546 θ) X → w399838.w524132 b →
  Fintype.card κ ≤ b → w992178 θ (F.dim X (F.w357546 θ) X) b X → Monotone f → (∀ x, w399838.A 1 x ≤ f x) → w387379 X θ w060384 f →
    w212946 X θ w060384 fun δ => f^[3 * b + 9] (δ + b)
omit [Fintype κ] in
theorem w059348 {ω ω' : ℕ} (h : w923175 Y θ w060384 ω V) (l : ω ≤ ω') : w923175 Y θ w060384 ω' V :=
  ⟨h.1, h.2.1.trans l, fun W o => A.w992178.mono (h.2.2 W o) l⟩
theorem w064151 (fx : w409063) (hM : F.v827334 Y θ 𝒯) (w504903 : F.w989219 Y (F.w357546 θ) Y) {b : ℕ} {f : ℕ → ℕ} (hb : w524132 b) (hn : Fintype.card κ ≤ b)
    (hd : w992178 θ (F.dim Y (F.w357546 θ) Y) b Y) (f1 : Monotone f) (w085608 : ∀ x, x ≤ f x) (w794211 : w387379 Y θ w060384 f) :
    w212946 Y θ w060384 fun δ => (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) := by
  rintro δ V ⟨𝒢, g1, hV⟩
  beta_reduce
  have hE := A.w699329 fx hM w504903 (Nat.add_le_add_right hn 2) (A.w992178.mono hd (Nat.le_add_right b 2))
  have w747348 : (b + 2) ^ A.w219224 (Fintype.card κ) + 1 ≤ E 1 b := w938564 hb (Le.add (Le.pow (Le.add (.v570375 le_rfl) .v952775)
    (Le.mul (Le.pow .v952775 (Le.mul (Le.add (.v570375 hn) .v952775) (Le.add (.v570375 hn) .v952775))) (Le.pow (Le.add (.v570375 hn) .v952775) .v952775))) .v952775)
  generalize (b + 2) ^ A.w219224 (Fintype.card κ) = b₀ at hE w747348
  have e := Fintype.equivFin κ
  generalize Fintype.card κ = n at e hn
  have w611070 : Monotone fun e => f (E 1 e) := fun _ _ h => f1 (w689939 1 h)
  have f2 : ∀ x, x ≤ f (E 1 x) := fun x => (w633640 1 x).trans (w085608 _)
  have w583709 := w633640 1 b
  have u := v952775 hb hn w611070 f2 (w583709.trans (Nat.le_add_left _ δ))
  have w277002 : 65536 ≤ b := hb
  have sY : ∀ W, F.w061664 Y (F.w357546 θ) w060384 V W → W ⊆ Y := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q w087246 w105579 w358612 using fun W (h : F.w061664 Y (F.w357546 θ) w060384 V W) => v439092 fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f (E 1 d) → 1 ≤ d → (∀ W, F.w061664 Y (F.w357546 θ) w060384 V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f (E 1 d) ∧ (∀ F ∈ Fs, w510821.w662836 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f (E 1 d))
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | F.w061664 Y (F.w357546 θ) w060384 V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 w560602 =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, w560602 W h l⟩⟩
  obtain ⟨t1, t2, w823203⟩ := w510821.w423606 (w510821.w091492 w510821.w175995 w510821.w452618) n (δ + E 1 b) ⊤ (fun e => f (E 1 e))
    (q '' {W | F.w061664 Y (F.w357546 θ) w060384 V W}) (by omega) (by omega) w611070 f2 (Set.forall_mem_image.2 w087246) fun d p hd hp hR => by
      by_cases ex : ∃ W, F.w061664 Y (F.w357546 θ) w060384 V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, w247127, w187560⟩ := ex
      obtain ⟨τ, hτ⟩ := w247127.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := v272779 fx hM hE (w747348.trans ((Nat.le_add_left _ _).trans hd)) e hp hR hτ (sY _ w247127 hτ) w187560.le
        (w358612 _ w247127)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (w105579 W h) (w358612 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, w456038, w475049⟩, -⟩, ⟨σ, s1, s2⟩, w624511⟩ := w794211 _ V' v1 (A.w992178.mono (w398810 v3) (w633640 1 d))
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k w475049).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (w475049.totalDegree_le.trans w456038)) (by omega) fun W h l => (w358612 W h Θ k w475049).2 ?_
        have c1 : W ⊆ V' := w612424 v1.1 h.1.1 fun Q k a b => (w358612 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine w624511 W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (w741303 (w105579 W h) (w358612 W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, w475049⟩, -⟩ := g1 P a
        exact (v2 P k w475049).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, w456038, w475049⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (w475049.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (w358612 W h P k w475049).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, F.w989219 Y (F.w357546 θ) W → F.w989219 Y (F.w357546 θ) W' → v753664 θ e r W → v753664 θ e r W' → W = W' := fun a b c d =>
    (w612424 b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (w612424 a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | F.w061664 Y (F.w357546 θ) w060384 V W} := fun W h W' h' z => eq h.1 h'.1 (w358612 W h) (z ▸ w358612 W' h')
  have w780697 : δ + E 1 b ≤ (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f (E 1 e)))
    (fun e => (f2 e).trans (w633640 1 _)) (Nat.zero_le (b + 2)) (δ + E 1 b)
  generalize (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) = ω at u w780697 ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := v272779 fx hM hE (w747348.trans ((Nat.le_add_left _ _).trans w780697)) e (w087246 W h) (w510821.R.w744359
    ((Nat.le_self_pow (by positivity) _).trans u) (w823203 _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (w358612 W h)
  · exact absurd (a3 _ W (sY W h) (w105579 W h) (w358612 W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (w358612 W h) v2
    exact w398810 v3

theorem w730706 (fx : w409063) : w681331 := fun P κ _ Y θ 𝒯 w060384 b f hM w504903 hb hn hd f1 f2 w794211 δ V c => by
  have w085608 : ∀ x, x ≤ f x := fun x => (lt_ack_right 6 x).le.trans (f2 x)
  have w277002 : 65536 ≤ b := hb
  have e : ∀ x, b ≤ x → E 1 x ≤ f x := fun x l => (w978724 (by omega) (by omega)).trans (f2 x)
  have it : ∀ k x, x ≤ f^[k] x := Function.id_le_iterate_of_id_le w085608
  have u : ∀ k x y, x ≤ y → b ≤ y → (fun e => E 1 (f (E 1 e)))^[k] x ≤ f^[3 * k] y := fun k => by
    induction k with
    | zero => exact fun _ _ l _ => l
    | succ k ih =>
      intro x y l l'
      rw [Nat.mul_succ, Function.iterate_add_apply f, Function.iterate_succ_apply]
      exact ih _ _ ((w689939 1 (f1 ((w689939 1 l).trans (e y l')))).trans (e _ (l'.trans (it 2 y)))) (l'.trans (it 3 y))
  refine w059348 (w064151 fx hM w504903 hb hn hd f1 w085608 w794211 δ V c) ((u _ _ (f^[3] (δ + b)) ?_ (le_add_self.trans (it 3 _))).trans_eq
    (Function.iterate_add_apply f _ 3 _).symm)
  have l : b ≤ f (δ + b) := le_add_self.trans (w085608 _)
  have h : Le 99 (f (δ + b)) (δ + E 1 b) := Le.add (.v570375 (le_self_add.trans (w085608 _))) (.v570375 ((e b le_rfl).trans (f1 le_add_self)))
  exact (w938564 (le_trans w277002 l) h).trans ((e _ l).trans (w085608 _))
theorem w866782 (fx : w409063) (hM : F.v827334 Y θ 𝒯) (h : F.w989219 Y (F.w357546 θ) V) : ∃ ω, w992178 θ (F.dim Y (F.w357546 θ) V) ω V := by
  classical
  suffices ∀ c : Fin (F.dim Y (F.w357546 θ) V + 2) → κ, ∃ k, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous k ∧ ∀ p ∈ V, eval (θ p ∘ c) Q = 0 by
    choose k Q a b c using this
    exact ⟨univ.sup k, fun i => ⟨Q i, a i, ⟨⟨k i, le_sup (mem_univ i), b i⟩, fun _ => trivial⟩, c i⟩⟩
  intro c
  by_cases z : ∃ p ∈ V, θ p (c 0) ≠ 0
  swap
  · exact ⟨1, X 0, X_ne_zero 0, isHomogeneous_X ℂ 0, fun p m => (eval_X _).trans (by_contra fun n => z ⟨p, m, n⟩)⟩
  obtain ⟨Q, i⟩ := not_forall.1 fun i : F.w810372 (F.w255389 θ (c 0) V) (c ∘ Fin.succ) => Nat.not_succ_le_self _
    ((((fx.w294458 κ _ (((fx.w227671 _ _ Y θ 𝒯 hM).2 (c 0)).1 V h z).1).1 _).2 ⟨_, i⟩).trans ((fx.w602140 _ _ Y θ 𝒯 hM).2 V _ h z).ge)
  obtain ⟨i, n⟩ := Classical.not_imp.1 i
  refine ⟨_, v080706 0 (rename Fin.succ Q), fun e => n (MvPolynomial.funext fun x => ?_), w045846 _ _, w678797 (θ := fun p => θ p ∘ c)
    (mem_vanishingIdeal_iff.2 (Set.forall_mem_image.2 fun p m => ?_))⟩
  · have := (w203743 (c₀ := 0) (rename Fin.succ Q) (y := Fin.cons 1 x) one_ne_zero).1 (by rw [e, map_zero])
    rw [aeval_rename] at this
    exact ((congrArg (eval · Q) (_root_.funext fun i => (div_one (x i)).symm)).trans this).trans (map_zero _).symm
  · have := mem_vanishingIdeal_iff.1 i _ ⟨p, m, rfl⟩
    rw [aeval_rename] at this ⊢
    exact this
theorem w174500 (fx : w409063) (hM : F.v827334 Y θ 𝒯) (h : {W | F.w061664 Y (F.w357546 θ) w060384 V W}.Finite) : ∃ ω, w923175 Y θ w060384 ω V := by
  choose! ω d using fun W (o : F.w061664 Y (F.w357546 θ) w060384 V W) => w866782 fx hM o.1
  obtain ⟨b, l⟩ := (h.image ω).bddAbove
  exact ⟨_ + b, h, le_self_add, fun W o => A.w992178.mono (d W o) ((l ⟨W, o, rfl⟩).trans le_add_self)⟩
theorem w350175 (fx : w409063) (hM : F.v827334 Y θ 𝒯) (z : F.w485932 Y (F.w357546 θ) w060384) (h : F.v556251 Y (F.w357546 θ) V) :
    {W | F.w061664 Y (F.w357546 θ) w060384 V W}.Finite := by
  obtain ⟨-, w570428, w074350, -⟩ := fx.w398042 _ _ _ (fx.w602140 _ _ Y θ 𝒯 hM).1
  obtain ⟨f, e⟩ := w570428 V h
  refine (f.biUnion fun Z m => z Z m.1.1).subset fun W o => ?_
  obtain ⟨Z, m, s⟩ := (w074350 _ f fun Z m => m.1.1.1).2 W o.1 (o.2.1.trans e.le)
  exact Set.mem_biUnion m ⟨o.1, s, fun W' a b c => o.2.2 W' a b (c.trans m.1.2)⟩
end w837530.w678882
