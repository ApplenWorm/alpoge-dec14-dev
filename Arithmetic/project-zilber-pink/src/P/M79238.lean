import P.M24587
import P.M24252
import P.M77520

set_option autoImplicit false
noncomputable section
namespace w837530.Q.w251149
open w581521 w175273 w175273.w892357 MvPolynomial w399838.K Set w964983
open w399838 (w524132 A w265480 w733626 w671894 w547025)
open w299695 (Le E)
open w810138 (w478944)
open w810138.F (w357546)
open w399838.K.P (w377051)

theorem w382937 {P : Type} {X V W Z : Set P} {𝓕 : Set (P → ℂ)} {w060384 : Set P → Prop} (n1 : w810138.F.w966260) (n : w810138.F.w937705 X 𝓕)
    (o : w810138.F.w061664 X 𝓕 w060384 V W) (l : IsLeast {S | w060384 S ∧ W ⊆ S} Z) : Maximal (fun Y => w810138.F.w989219 X 𝓕 Y ∧ Y ⊆ V ∩ Z) W := by
  obtain ⟨-, -, -, w570428, w074350⟩ := n1 _ _ _ n
  refine ⟨⟨o.1, subset_inter o.2.1 l.1.2⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans inter_subset_left)
  have p := (w074350 W o.1).2 Y a ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, w060384 S ∧ Y ⊆ S ∧ w810138.F.dim X 𝓕 S = m}) ⟨Z, l.1.1, b.trans inter_subset_right, rfl⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, w060384 S ∧ W ⊆ S ∧ w810138.F.dim X 𝓕 S = m}) ⟨_, Z, l.1.1, l.1.2, rfl⟩
  have := w570428 _ _ (l.2 ⟨r1, r2⟩)
  unfold w810138.F.w316019 at *
  omega
theorem w390982 {P κ : Type} [Fintype κ] {X V Z : Set P} {Θ : P → κ → ℂ} {R : ℕ} (v : w810138.F.v556251 X (w357546 Θ) V) (z : Z ⊆ X) (a : w688233 Θ R V)
    (b : w688233 Θ R Z) : w688233 Θ R (V ∩ Z) := by
  obtain ⟨T, t, rfl⟩ := v
  intro _ x _ x' u ⟨p, m, o⟩
  obtain ⟨q, w087246, s, -, w105579⟩ := a _ _ _ _ u ⟨p, m.1, o⟩
  obtain ⟨y, w223984, s', s1, y2⟩ := b _ _ _ _ u ⟨p, m.2, o⟩
  refine ⟨y, ⟨⟨z w223984, fun f i => ?_⟩, w223984⟩, s', s1, y2⟩
  obtain ⟨k, Q, h, -, rfl⟩ := t i
  have e : eval x' Q = 0 := by rw [w105579, v568754.w615984 h]; exact mul_eq_zero_of_right _ (w087246.2 _ i)
  rw [y2, v568754.w615984 h] at e
  exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ s1)
theorem w064912 {g r a b : ℕ} {B : w892357 g} {l : B.L r} (h : w892357.w117227 l a) (u : a ≤ b) : w892357.w117227 l b :=
  ⟨h.1.imp fun _ k => ⟨k.1, k.2.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ v =>
    ⟨fun i j => (v.1 i j).trans (Int.ofNat_le.2 u), v.2⟩⟩)⟩, h.2.imp fun _ k => ⟨k.1.trans u, k.2⟩⟩
theorem w514658 {P κ : Type} [Fintype κ] {V : Set P} {Θ : P → κ → ℂ} {R R' : ℕ} (h : w688233 Θ R V) (l : R ≤ R') : w688233 Θ R' V := w377051 h l
attribute [local irreducible] w399838.A w299695.E
variable (a : w481439) (w296653 : w879633) (w001567 : w660895) (w085240 : w061500) (w397363 : w663842)
include a w296653 w001567 w085240 w397363
theorem v537254 {P κ κ' : Type} [Fintype κ] [Fintype κ'] {X V : Set P} {Θ : P → κ → ℂ} {θ : P → κ' → ℂ} (ε : κ' ≃ κ) (w221971 : ∀ z k, θ z k = Θ z (ε k))
    (w621253 : w357546 θ = w357546 Θ) {𝒯} (w097175 : w810138.F.v827334 X Θ 𝒯) {w060384 : Set P → Prop} {w632472 : Set P → ℕ → Prop} (sub : ∀ Z, w060384 Z → w810138.F.v556251 X (w357546 θ) Z) {F : ℕ → ℕ} {R : ℕ}
    (γ : w265480 F) (b : w524132 R) (n : Fintype.card κ' ≤ F^[2] R) (zp : ∀ Q, F^[1] R ≤ Q → w056784.w059079 X θ w060384 w632472 Q (F Q))
    (hs : ∀ Z ω, ω ≤ F^[8] R → w632472 Z ω → w688233 Θ (F^[9] R) Z) (cl : w810138.F.v556251 X (w357546 Θ) V) (v : w688233 Θ R V) :
    {W | w810138.F.w061664 X (w357546 Θ) w060384 V W}.Finite ∧ {W | w810138.F.w061664 X (w357546 Θ) w060384 V W}.ncard ≤ w733626 F R ∧
      ∀ W, w810138.F.w061664 X (w357546 Θ) w060384 V W → w688233 Θ (w733626 F R) W := by
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => w805401 γ h R
  have n' := (Fintype.card_congr ε).ge.trans n
  have gp : w671894 (F^[3] R) (w547025 V θ θ) := w377051 (w964983.self w296653 (w774495 γ b 2) n n' ε.symm
    (fun p i => by rw [w221971, ε.apply_symm_apply]) (w514658 v (up (m := 0) (by omega)))) (w537118 γ 1 le_rfl)
  obtain ⟨𝒢, c, g1, g2, w120277⟩ := w886839 w296653 (w774495 γ b 3) (n.trans (up (by omega))) (n.trans (up (by omega))) w001567 gp w085240 w397363 (T := ∅) (fun _ => False.elim)
    (show w810138.F.v556251 X (w357546 θ) V by rwa [w621253]) (fun w m => ⟨w, ⟨m, fun _ => False.elim⟩, 1, one_ne_zero, (one_smul _ _).symm⟩)
    fun p m => ⟨p, m.1, rfl⟩
  have w269045 : A 20 (F^[3] R) ≤ F^[6] R := w537118 γ 3 le_rfl
  obtain ⟨ω, w247127, w⟩ := zp _ ((up (n := 3) (by omega)).trans (w399838.w060607.w214441 20 _)) 1
    (w399838.K.P.v224196 ((w774495 γ b 3).trans (w399838.w060607.w214441 20 _))) 𝒢 g1 c _ _ g2
  have w741384 : ∀ {j}, Le j (F^[7] R) (A 19 (F^[3] R)) := Le.v570375 (w537118 γ 4 le_rfl)
  replace w247127 : ω ≤ F^[8] R := le_trans (by exact_mod_cast w247127) (v512875 γ b 7 (((w741384.add w741384).add (Le.v952775 (a := 2))).pow (Le.v570375 (w922984 γ w269045))))
  rw [← w120277, w621253] at w
  refine ⟨w.1, w.2.1.trans (w247127.trans (up (n := 99) (by omega))), fun W o => ?_⟩
  obtain ⟨-, Z, z, d⟩ := w.2.2 W o
  have no := (a.G.f.w602140 _ _ _ _ 𝒯 w097175).1
  have w684624 := sub Z z.1.1
  rw [w621253] at w684624
  have k : w688233 Θ (A 9 (F^[9] R)) W := H.w542701.v387518 a.G.f.w398042 a.G.f.w602140 w001567 _ _ _ _ 𝒯 _ _ _ w097175 (w774495 γ b 9) (n'.trans (up (by omega)))
    ((a.G.f.w398042 _ _ _ no).1 _ _ cl w684624) (w382937 a.G.f.w398042 no o z)
    (w390982 cl (fun _ m => w684624.elim fun _ u => (u.2.le m).1) (w514658 v (up (m := 0) (by omega))) (hs Z ω w247127 d))
  exact w514658 k ((w537118 γ 1 le_rfl).trans (up (n := 99) (by omega)))
theorem v102653 : w906011 := by
  intro lm F S x ⟨fa, ht, zp⟩ g r M R B lv w785716 s Θ
  have γ := x.w779923.tow265480
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => w805401 γ h R
  obtain ⟨h, 𝒟, ε, f, e, k⟩ := w145038 a lm fa lv r B
  obtain ⟨t, n, -⟩ := k R _ b w785716.2 ((w299695.w633640 95 M).trans w785716.1) (w029068 (m := 0) γ b le_rfl) (w128656 s (up (m := 0) (by omega)))
  have hs : ∀ m (l : B.L r) y, w668408 l y → w892357.w117227 l (F^[m + 1] R) → w688233 Θ (F^[m + 1 + 1] R) (w059429 M (v460018 l y)) := fun m l y c d =>
    w514658 (Θ := Θ) (ht g M ⟨lv.1, (Nat.factorial_dvd_factorial (w299695.w848451 (by omega) _)).trans lv.2⟩ _ f _ (w262448 t (up (by omega))) l y c d)
      (w922984 γ le_rfl)
  have w221971 : ∀ z k, f.v657442.θ z k = Θ z (ε k.1, k.2) := fun x i => congrArg (· * (S.C B.D).θ M x.2 i.2) (e x.1 i.1)
  obtain ⟨𝒯, w097175⟩ := h.mod
  refine ⟨fun l y c d => w514658 (hs 0 l y c (w064912 d (up (m := 0) (by omega)))) (up (n := 99) (by omega)), fun V cl v => ?_⟩
  refine v537254 a w296653 w001567 w085240 w397363 (θ := f.v657442.θ) (w632472 := w632472 M) (ε.prodCongr (.refl _)) w221971 (w228282.w018871.w122194 (ε.prodCongr (.refl _)) w221971 _) w097175
    (fun Z z => (f.spec.sub Z z).1.1) γ b (n.trans (w922984 γ le_rfl)) (fun Q l => zp g M lv _ f Q (w262448 t l)) ?_ cl v
  rintro _ ω u ⟨l, y, c, d, rfl⟩
  exact hs 7 l y c (w064912 d u)
end w837530.Q.w251149
