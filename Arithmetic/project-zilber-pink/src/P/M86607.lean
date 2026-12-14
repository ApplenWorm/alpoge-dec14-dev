import P.M96703
import P.M71329
import P.M26471
import P.M45598
import P.M46262

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace w399838.w814828
open w581521 w581521.w380013 w399838.Y
theorem w859732 {R R' : ℕ} {z : ℂ} (h : w123946 R z) (l : R ≤ R') : w123946 R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Int.ofNat_le.2 l), h.2.2.2⟩
theorem w479130 {n R R' : ℕ} {L : w148367 n} (h : v721114 L R) (l : R ≤ R') : v721114 L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
def w236842 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
class w028937 extends Sc where
  w191519 : ∀ {D : w063846} {C : D.v410370} {s K N}, w933418.w132440 C s K N → w632472
  w287158 : w063846 → w632472
  lc : w911996 → w063846 → w632472
  w797567 : ∀ S D R, (lc S D).p R → (S.C D).r 3 ≤ R ∧ w123946 R ((S.C D).ζ 3)
instance : v686540 ℂ := ⟨fun z => ⟨(w123946 · z), w859732⟩⟩
instance (n : ℕ) : v686540 (w148367 n) := ⟨fun L => ⟨v721114 L, w479130⟩⟩
instance (D : w063846) : v686540 D.v410370 := ⟨fun C => w943200 (C.r 3)⟩
instance : v686540 (IntermediateField ℚ ℂ) := ⟨fun E => .v376620 fun R => ∃ ζ, w123946 R ζ ∧ E = .adjoin ℚ {ζ}⟩
instance (n l : ℕ) : v686540 (w692049.w555103 n l) := ⟨fun H => w943200 H.L⟩
instance : v686540 w933418.v088177 := ⟨fun s => w943200 s.L⟩
instance : v686540 w681938 := ⟨fun s => w943200 s.s⟩
variable [w028937] {S : w632472} {i j k R : ℕ}
instance : v686540 w063846 := ⟨fun D => (w632472.v376620 (w224615 D)).v873474 (w028937.w287158 D)⟩
instance {D : w063846} (C : D.v410370) (s K N) : v686540 (w933418.w132440 C s K N) := ⟨w028937.w191519⟩
instance {D : w063846} (C : D.v410370) : v686540 (w837581 D C) := ⟨fun g => (w943200 g.tow681938).v873474 ((w943200 g.H₀).v873474 ((w943200 g.P₀).v873474 ((w943200 g.N₀).v873474
  (.all fun a : g.𝒢 => w943200 a.1))))⟩
def w859874 (S : w911996) (D : w063846) : w632472 := w028937.lc S D

theorem w443437 (k R : ℕ) : A k R ≤ w779882 k R := (ack_mono_right 6 : Monotone (ack 6)).iterate_le_of_le Sc.le k R
theorem w497964 (R : ℕ) : w524132 (w779882 2 R) := (w488775.v458496 (S := .top) (a := 65536)).le R trivial
theorem w349825 (j R : ℕ) : A j (w779882 2 R) ≤ w779882 (j + 2) R := (w443437 j _).trans (w317782 j 2 R).ge
theorem w283499 {T U : w632472} (j : ℕ) (h : ∀ R, w524132 R → T.p R → U.p (A j R)) [x : w488775 S T i] : w488775 S U (Nat.add (Nat.add j 2) i) :=
  ⟨fun R s => U.mono (h _ (w497964 _) (T.mono (x.le R s) (w214441 2 _))) ((w349825 j _).trans (w317782 (j + 2) i R).ge)⟩
theorem v132842 {β : Type} {F : β → w632472} {P : β → Prop} (j : ℕ) (o : ∃ c, P c) (h : ∀ R, w524132 R → S.p R → ∃ c, (F c).p (A j R) ∧ P c)
    [Le (Nat.add j 2) k] : w213904 S k F P :=
  .v376620 o fun R s => (h _ (w497964 R) (S.mono s (w214441 2 R))).imp fun c h => ⟨(F c).mono h.1 ((w349825 j R).trans (w894628 Le.le le_rfl)), h.2⟩
theorem w059283 {β γ : Type} {F : β → w632472} {G : γ → w632472} {P : β → γ → Prop} (j : ℕ) (o : ∃ c d, P c d)
    (h : ∀ R, w524132 R → S.p R → ∃ c, (F c).p (A j R) ∧ ∃ d, (G d).p (A j R) ∧ P c d) [Le (Nat.add j 2) k] :
    w213904 S k F fun c => w213904 S k G (P c) := by
  obtain ⟨c, a, b⟩ := (v132842 (S := S) (k := k) (F := fun x : β × γ => (F x.1).v873474 (G x.2)) (P := fun x => P x.1 x.2) j
    (let ⟨c, d, h⟩ := o; ⟨(c, d), h⟩) fun R b s => let ⟨c, u, d, v, w⟩ := h R b s; ⟨(c, d), ⟨u, v⟩, w⟩).ex
  exact .intro c.1 (b := ⟨fun R s => (a.le R s).1⟩) (.intro c.2 (b := ⟨fun R s => (a.le R s).2⟩) b)
theorem w777398 {n l : ℕ} {H : w692049.w555103 n l} {P : ℕ → Prop} (o : ∃ c, P c) (h : w476069.Sc R H.L → 99 ≤ R → ∃ c ≤ w476069.w534253 R j, P c) (b : w524132 R)
    (s : ((w943200 n).v873474 ((w943200 l).v873474 (w943200 H))).p R) (e : j < 99 := by decide) : ∃ c : ℕ, (w943200 c).p (A 1 R) ∧ P c :=
  (h s.2.2 (w476069.w794091 b)).imp fun _ h => ⟨h.1.trans (w476069.w682385 b (e.trans_le (w476069.w794091 b))), h.2⟩
theorem w722080 : w265480 (A 9) := ⟨(ack_mono_right 6 : Monotone (ack 6)).iterate 9, fun _ => le_rfl⟩
theorem w305675 {X : Prop} {P} {e : X = w476069.v783589 P} (o : X) (h : w476069.w982008 (A 9) X e) [Le 11 k] (n l : ℕ) (H : w692049.w555103 n l) (σ : w476069.Std H) :
    w213904 ((w943200 n).v873474 ((w943200 l).v873474 ((w943200 H).v873474 S))) k w943200 fun c => 0 < c ∧ ∀ Λ, P H c Λ :=
  v132842 9 ((e ▸ o) n l H σ) fun R b s => h n l H σ R b s.2.2.1
theorem w786029 {α : Type} {T : α → w632472} {P : α → ℕ → Prop} {s : Set α} (f : s.Finite) (h : ∀ a, w213904 (T a) j w943200 (P a))
    (b : ∀ a ∈ s, w488775 S (T a) i) : w213904 S (Nat.add j i) w943200 fun c => ∀ a ∈ s, ∃ c' ≤ c, P a c' :=
  .intro (f.toFinset.sup fun a => (h a).choose) (b := ⟨fun R t => Finset.sup_le fun a m =>
    have := b a (f.mem_toFinset.1 m); (w488775.v570375 (U := T a) (i := j) (T := w943200 (h a).choose)).le R t⟩) fun a m =>
    ⟨_, Finset.le_sup (f := fun a => (h a).choose) (f.mem_toFinset.2 m), (h a).v346426⟩
theorem w010004 {α : Type} [v686540 α] {s : Set α} (f : s.Finite) (c : α → ℕ) (b : ∀ a ∈ s, w488775 S (w943200 a) i)
    [h : ∀ a, w488775 (S.v873474 (w943200 a)) (w943200 (c a)) j] : w213904 S (Nat.add j i) w943200 fun z => z ∈ upperBounds (c '' s) :=
  .intro (f.toFinset.sup c) (b := ⟨fun R t => Finset.sup_le fun a m => ((h a).le _ ⟨S.mono t (w214441 i R),
    (b a (f.mem_toFinset.1 m)).le R t⟩).trans (w317782 j i R).ge⟩) fun _ ⟨_, m, e⟩ => e ▸ Finset.le_sup (f.mem_toFinset.2 m)
theorem w100606 {β γ : Type} {F : β → w632472} {G : γ → w632472} {P : β → γ → Prop} (h : w213904 S k F fun c => w213904 S k G (P c)) :
    ∃ c, w588642 S (F c) k ∧ ∃ d, w588642 S (G d) k ∧ P c d := h.ex.imp fun _ h => ⟨h.1, h.2.ex⟩
instance {α : Type} [Fintype α] [w488775 S (w943200 (Fintype.card α + 1)) i] : w488775 S (w943200 (Fintype.card (Option α))) i :=
  .w822515 (T := w943200 (Fintype.card α + 1)) fun _ h => Fintype.card_option.trans_le h
section
variable {n : ℕ} {L : w148367 n} [w488775 S (w943200 L) i]
instance : w488775 S (w943200 L.c) i := .w822515 (T := w943200 L) fun _ h a b c => Int.ofNat_le.1 (Int.natCast_natAbs _ ▸ h.2 a b c)
instance : w488775 S (w943200 (w825663 L ℤ).det) (Nat.add (Nat.add 1 2) i) := w283499 (T := w943200 L) 1 fun _ b h =>
  ((w476069.w770866 (w476069.w794091 b) h.1 (w476069.Sc.w825663 h)).w731930 (k := 2) (w476069.w794091 b) (by nlinarith [w476069.w794091 b])).trans
    (w476069.w682385 b ((by decide : 2 < 99).trans_le (w476069.w794091 b)))
end
section
variable {D : w063846} [w488775 S (w943200 D) i]
instance : w488775 S (w943200 D.L) i := .w822515 (T := w943200 D) fun _ ⟨⟨_, l, h⟩, _⟩ => w479130 h.2.1 l
instance : w488775 S (w943200 D.n) i := .w822515 (T := w943200 D.L) fun _ h => h.1
end
instance {D : w063846} {C : D.v410370} [x : w488775 S (w943200 C) i] : w488775 S (w943200 (C.r 3)) i := x
instance {Z : w911996} {D : w063846} [w488775 S (w859874 Z D) i] : w488775 S (w943200 (Z.C D)) i := .w822515 (T := w859874 Z D) fun _ h => (w028937.w797567 _ _ _ h).1
instance {Z : w911996} {D : w063846} [w488775 S (w859874 Z D) i] : w488775 S (w943200 ((Z.C D).ζ 3)) i := .w822515 (T := w859874 Z D) fun _ h => (w028937.w797567 _ _ _ h).2
instance {z : ℂ} [w488775 S (w943200 z) i] : w488775 S (w943200 (IntermediateField.adjoin ℚ {z})) i := .w822515 (T := w943200 z) fun R h => ⟨R, le_rfl, z, h, rfl⟩
def v541060 : Prop := w213904 .top (v836415 1) w943200 (w236842 fun h : w810138.w527224.w164138 => h)
instance {n l : ℕ} {H : w692049.w555103 n l} [x : w488775 S (w943200 H) i] : w488775 S (w943200 H.L) i := x
section
variable {s : w681938} [x : w488775 S (w943200 s) i]
instance : w488775 S (w943200 s.s) i := x
instance : w488775 S (w943200 s.H) i := .w822515 (T := w943200 s) fun _ h => show v721114 s.H.L _ from s.hH.2.1 ▸ h
instance : w488775 S (w943200 s.l) i := .w822515 (T := w943200 s) fun _ h => (w476069.v289906 s.hH.1).trans h.1
end
section
variable {s : w933418.v088177} [x : w488775 S (w943200 s) i]
instance : w488775 S (w943200 s.N) i := .w822515 (T := w943200 s) fun _ h => h.1
instance : w488775 S (w943200 s.L) i := x
instance : w488775 S (w943200 s.m) i := .w822515 (T := w943200 s.N) fun _ h => le_trans (by
  simpa using (Fintype.card_congr s.low).trans_le (Fintype.card_subtype_le _)) h
end
variable {D : w063846} {C : D.v410370} {g : w837581 D C} [w488775 S (w943200 g) i]
instance : w488775 S (w943200 g.tow681938) i := .w822515 (T := w943200 g) fun _ h => h.1
instance : w488775 S (w943200 g.N₀) i := .w822515 (T := w943200 g) fun _ h => h.2.2.2.1
instance : w488775 S (w943200 g.r) i := .w822515 (T := w943200 g.N₀) fun _ h => (Nat.le_of_dvd g.w672876.2.1 ((dvd_mul_left _ _).trans g.w672876.2.2.1)).trans h
instance : w488775 S (w943200 g.H₀) i := .w822515 (T := w943200 g) fun _ h => h.2.1
instance : w488775 S (w943200 g.l₀) i := .w822515 (T := w943200 g.H₀) fun _ h => (w476069.v289906 g.w763651.1).trans h.1
instance : w488775 S (w943200 g.P₀) i := .w822515 (T := w943200 g) fun _ h => h.2.2.1
theorem w829312 {a} (m : a ∈ g.𝒢) : w488775 S (w943200 a) i := .w822515 (T := w943200 g) fun _ h => h.2.2.2.2 ⟨a, m⟩

end w399838.w814828
