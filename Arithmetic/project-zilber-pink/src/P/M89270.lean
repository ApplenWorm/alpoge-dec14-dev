import P.M31363
import P.M76228
import P.M01055
import P.M07053
import P.M99235

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace w399838.w930260
open w581521 Matrix
open w581521.W (w039537 w093127)
open w581521.w926680 (w871141 w373212 w697109 w651324 w704127 w055914 w230289 v782114)
def w236842 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def v983668 {X : Prop} {P : ℕ → Prop} (_ : X → w810138.w143928 P) := P
def w265444 {X : Prop} {P : ℕ → ℕ → Prop} (_ : X → w810138.w143928 fun M => ∃ c, P M c) := P
instance w750121 (n : ℕ) : v686540 (w148367 n) := ⟨fun L => (w943200 n).v873474 (w943200 L.c)⟩
instance w229113 : v686540 w063846 := ⟨fun D => .v376620 fun R => w524132 R ∧ v721114 D.L R ∧ w436018 ℝ R D.y₀⟩
def w920358 {σ K : Type} [CommRing K] (x : σ → K) : w632472 := ⟨fun R => ∀ i, w123946 R (x i), fun h l i =>
  let ⟨P, a, b, c, d⟩ := h i; ⟨P, a, b.trans l, fun j => (c j).trans (by exact_mod_cast l), d⟩⟩
def w344495 (D : w063846) : w632472 := .v376620 fun R => ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : Lie.w290982 D.L J E A ⊤),
  Lie.w296332 E ∧ P.v359527 ∧ Aᵀ = A ∧ 2 ≤ r ∧ E ≤ IntermediateField.adjoin ℚ {z ∈ E | w123946 R z} ∧ ∀ i, (w920358 (P.e i)).p R ∧ (w920358 (P.f i)).p R
abbrev w417379 (D : w063846) : w632472 := (w943200 D).v873474 (w344495 D)
abbrev w065886 (D : w063846) (y : w295602 D.n ℝ) (t : Fin 2 → w427199 D.n ℚ) : w632472 := (w417379 D).v873474 ((w920358 y).v873474 (w943200 t))
abbrev w381933 {n : ℕ} (H : w063846) (φ : Matrix (Fin n) (Fin H.n) ℚ) (c : w295602 n ℝ) : w632472 := (w943200 H).v873474 ((w943200 φ).v873474 (w920358 c))
section
variable {D : w063846} {m k : ℕ} (ρ : Fin D.n → w427199 m ℚ) (ψ a : w427199 m ℚ)
def w413957 (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : w427199 m ℚ) : w632472 := .v376620 fun R => ∃ Ψ : w427199 m (MvPolynomial (Fin m × Fin m) ℚ),
  (∀ i j, v071449 R (Ψ i j)) ∧ w236842 (fun h : w055914 ρ ψ a 0 φ e => h.ext) Ψ
abbrev w678417 (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : w427199 m ℚ) : w632472 := (w943200 e).v873474 (w413957 ρ ψ a φ e)
variable (y : w295602 D.n ℝ) (z : w427199 m ℝ) (t : Fin 2 → w427199 D.n ℚ) (e : Fin 2 → w427199 m ℚ)
abbrev w873665 : w632472 := (w065886 D y t).v873474 ((w943200 m).v873474 ((w943200 ρ).v873474 ((w943200 ψ).v873474 ((w943200 a).v873474 ((w920358 fun p : _ × _ => z p.1 p.2).v873474 (w943200 e))))))
def w848614 (Q : w632472 → Prop) : Prop := w704127 ρ ψ a y z t e ∧ Q (w873665 ρ ψ a y z t e) ∧ ∀ i, ∃ H φ c y' t', w651324 D (t i) H φ c ∧ w926680.v468098 H y' t' ∧
  Q ((w065886 H y' t').v873474 (w381933 H φ c)) ∧ ∀ j, ∃ H' φ' c' e', w651324 H (t' j) H' φ' c' ∧ e' * e i = e' ∧ (∀ b ∈ w697109 ρ a φ, b * w871141 e' = w871141 e' * b) ∧
    w055914 ρ ψ a (w039537 φ y' + c) (φ * φ') e' ∧ Q ((w381933 H' φ' c').v873474 (w678417 ρ ψ a (φ * φ') e'))
end
def w890078 (D : w063846) (y : w295602 D.n ℝ) (t : Fin 2 → w427199 D.n ℚ) : w632472 := .v376620 fun R => ∃ m ρ ψ a z e, w848614 (m := m) ρ ψ a y z t e (·.p R)
abbrev w430761 (D : w063846) (y : w295602 D.n ℝ) (t : Fin 2 → w427199 D.n ℚ) : w632472 := (w065886 D y t).v873474 (w890078 D y t)
def w409123 (D : w063846) : w632472 := .v376620 fun R => ∃ y t, w230289 D y t ∧ (w430761 D y t).p R
def w184398 {H : w063846} (s : w427199 H.n ℚ) : w632472 := .v376620 fun R => ∃ H' φ' c', w651324 H s H' φ' c' ∧ (w381933 H' φ' c').p R
instance w905825 {D : w063846} {t} : v686540 (w569026.w534253 D t) := ⟨fun W => .all fun i => ((w065886 (W.H i) (W.y i) (W.s i)).v873474 (w381933 (W.H i) (W.φ i) (W.c i))).v873474
  (.all fun j => w184398 (W.s i j))⟩
variable [Sc] {S T U : w632472} {i j k : ℕ} {β : Type} {F : β → w632472} {P Q : β → Prop}
theorem v918387 {X : (w632472 → Prop) → Prop} (m : ∀ Q Q' : w632472 → Prop, (∀ T, Q T → Q' T) → X Q → X Q') (o : X fun _ => True) :
    X (w588642 (.v376620 fun R => X (·.p R)) · 0) := by
  classical
  by_cases h : ∃ R, X (·.p R)
  · exact m _ _ (fun T t => ⟨fun R ⟨r, l, x⟩ => T.mono t ((Nat.find_min' h x).trans l)⟩) (Nat.find_spec h)
  · exact m _ _ (fun T _ => ⟨fun R ⟨r, _, x⟩ => (h ⟨r, x⟩).elim⟩) o
theorem w647180 {D y t} (h : w230289 D y t) : ∃ m ρ ψ a z e, w848614 (m := m) ρ ψ a y z t e (w588642 (w890078 D y t) · 0) :=
  v918387 (X := fun Q => ∃ m ρ ψ a z e, w848614 (m := m) ρ ψ a y z t e Q) (fun _ _ q ⟨m, ρ, ψ, a, z, e, d, s, u⟩ => ⟨m, ρ, ψ, a, z, e, d, q _ s, fun i =>
    let ⟨H, φ, c, y', t', h1, h2, h3, v⟩ := u i; ⟨H, φ, c, y', t', h1, h2, q _ h3, fun j =>
      let ⟨H', φ', c', e', g1, g2, w731638, w969539, w120277⟩ := v j; ⟨H', φ', c', e', g1, g2, w731638, w969539, q _ w120277⟩⟩⟩)
  (let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d, trivial, fun i => let ⟨H, φ, c, y', t', h1, h2, v⟩ := d.sub i
    ⟨H, φ, c, y', t', h1, h2, trivial, fun j => let ⟨H', φ', c', e', g1, g2, w731638, w969539⟩ := v j; ⟨H', φ', c', e', g1, g2, w731638, w969539, trivial⟩⟩⟩)
theorem w036039 {D} (h : v782114 D) : ∃ y t, w230289 D y t ∧ w588642 (w409123 D) (w430761 D y t) 0 :=
  v918387 (X := fun Q => ∃ y t, w230289 D y t ∧ Q (w430761 D y t)) (fun _ _ q ⟨y, t, a, b⟩ => ⟨y, t, a, q _ b⟩) (let ⟨y, t, a⟩ := h; ⟨y, t, a, trivial⟩)
theorem w678521 {H : w063846} {s} (h : ∃ H' φ' c', w651324 H s H' φ' c') : ∃ H' φ' c', w651324 H s H' φ' c' ∧ w588642 (w184398 s) (w381933 H' φ' c') 0 :=
  v918387 (X := fun Q => ∃ H' φ' c', w651324 H s H' φ' c' ∧ Q (w381933 H' φ' c')) (fun _ _ q ⟨x, y, t, a, b⟩ => ⟨x, y, t, a, q _ b⟩)
    (let ⟨x, y, t, a⟩ := h; ⟨x, y, t, a, trivial⟩)
theorem w588642.v153197 (b : w588642 S (T.v873474 U) i) : w588642 S T i := ⟨fun R s => (b.le R s).1⟩
theorem w588642.r (b : w588642 S (T.v873474 U) i) : w588642 S U i := ⟨fun R s => (b.le R s).2⟩
instance (priority := 90) w488775.v804236 {V : w632472} [x : w588642 V (T.v873474 U) i] {W : w632472} [z : w231743 (T.v873474 U) W] [y : w488775 S V j] : w488775 S W (Nat.add i j) :=
  ⟨fun R s => W.mono (z.le _ (x.le _ (y.le R s))) (w317782 i j R).ge⟩
instance w488775.w444354 {D : w063846} [w488775 S (w943200 D) i] : w488775 S (w943200 D.L) i := .w822515 (T := w943200 D) fun _ ⟨_, l, h⟩ =>
  ⟨h.2.1.1.trans l, fun a b c => le_trans (Int.ofNat_le.1 (Int.natCast_natAbs _ ▸ h.2.1.2 a b c)) l⟩
instance w488775.w807418 {D : w063846} [w488775 S (w943200 D) i] : w488775 S (w943200 D.n) i := .w822515 (T := w943200 D.L) fun _ h => h.1
instance w488775.v714144 {n : ℕ} {L : w148367 n} [w488775 S (w943200 L) i] : w488775 S (w943200 L.c) i := .w822515 (T := w943200 L) fun _ h => h.2
theorem w588642.eq {α : Type} [v686540 α] {a b : α} (h : a = b) : w588642 (w943200 b) (w943200 a) 0 := ⟨fun _ e => h ▸ e⟩
instance (priority := 70) w488775.lam {α γ : Type} [v686540 γ] {f : α → γ} [x : ∀ z, w488775 S (w943200 (f z)) i] : w488775 S (w943200 (no_index f)) i := ⟨fun R s z => (x z).le R s⟩
instance w488775.all {α : Type} {f : α → w632472} [x : ∀ z, w488775 S (f z) i] : w488775 S (.all f) i := ⟨fun R s z => (x z).le R s⟩
instance w488775.w890829 {n : ℕ} {s : Fin n} [w488775 S (w943200 n) i] : w488775 S (w943200 s.1) i := .w822515 (T := w943200 n) fun _ h => s.2.le.trans h
instance w488775.w235580 {ι : Type} [Fintype ι] [x : w488775 S (w943200 (Fintype.card ι + 1)) i] : w488775 S (w943200 (Fintype.card (Option ι))) i :=
  .w822515 (x := x) fun _ h => (Fintype.card_option (α := ι)).trans_le h
instance w488775.w389279 {n a : ℕ} [w488775 S (w943200 n) i] : w488775 S (w278451 fun c => n ≤ c + a) i := .w822515 (T := w943200 n) fun _ h _ m => le_add_right (le_trans h m)
instance w488775.w029762 {a b : ℤ} [x : w488775 S (w943200 (a.natAbs * b.natAbs)) i] : w488775 S (w943200 (a * b)) i := .w822515 (x := x) fun _ h => (Int.natAbs_mul a b).trans_le h
instance w488775.w137426 {a : ℕ} [x : w488775 S (w943200 a) i] : w488775 S (w943200 (no_index (OfNat.ofNat a : ℤ))) i := x
theorem w213170 (q : ℚ) : |q| ≤ q.num.natAbs := by
  rw [Rat.abs_def, Rat.divInt_eq_div]
  exact div_le_self (by positivity) (by exact_mod_cast q.den_pos)
instance w488775.w439556 {q : ℚ} [w488775 S (w943200 q) i] : w488775 S (w943200 ⌈q⌉₊) i := .w822515 (T := w943200 q) fun _ h =>
  Nat.ceil_le.2 ((le_abs_self q).trans ((w213170 q).trans (Nat.cast_le.2 h.1)))
instance w488775.w343542 {q : ℚ} [w488775 S (w943200 q) i] : w488775 S (w943200 (q : ℝ)) i := .w822515 (T := w943200 q) fun R h =>
  show |(q : ℝ)| ≤ R by exact_mod_cast (w213170 q).trans (Nat.cast_le.2 h.1)
instance w488775.w307261 {p q : ℚ} [w488775 S (w943200 p) i] [w488775 S (w943200 q) j] : w488775 S (w943200 (p * q)) (Nat.add 1 (Nat.add i j)) := .w285731 (T := w943200 p) (U := w943200 q) fun R h h' =>
  ⟨le_trans (by rw [Rat.mul_num]; exact (Int.natAbs_ediv_le_natAbs _ _).trans (Int.natAbs_mul _ _).le) ((Nat.mul_le_mul h.1 h'.1).trans (w857491 R).2.1),
    (Nat.le_of_dvd (Nat.mul_pos p.den_pos q.den_pos) (Rat.mul_den_dvd p q)).trans ((Nat.mul_le_mul h.2 h'.2).trans (w857491 R).2.1)⟩
theorem v832321 (c : ℕ → ℕ) (n : ℕ) : w213904 (w943200 ((Finset.range (n + 1)).sup c)) 0 w943200 (· ∈ upperBounds (c '' Set.Iic n)) :=
  ⟨(Finset.range (n + 1)).sup c, by rintro _ ⟨m, l, rfl⟩; exact Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))⟩
theorem w908866 {P : ℕ → ℕ → Prop} (h : ∀ m, w213904 (w943200 m) k w943200 (P m)) (n : ℕ) : w213904 (w943200 n) k w943200 fun c₀ => ∀ m ≤ n, ∃ c ≤ c₀, P m c := by
  choose c b hc using fun m => (h m).ex
  exact .intro ((Finset.range (n + 1)).sup c) (b := ⟨fun R s => Finset.sup_le fun m l => (b m).le R
    ((Nat.le_of_lt_succ (Finset.mem_range.1 l)).trans s)⟩) fun m l => ⟨c m, Finset.le_sup (Finset.mem_range.2 (by omega)), hc m⟩
theorem w213904.w354858 (f : ∀ c, P c → Q c) (h : w213904 S k F P) : ∃ c, Q c := h.w570199.imp f
theorem w213904.le {b : ℕ} {P : ℕ → Prop} (h : ∃ c ≤ b, P c) : w213904 (w943200 b) 0 w943200 P := let ⟨c, l, h⟩ := h; .intro c (b := .w309973 l) h
theorem w577516 (R : ℕ) : w524132 (w779882 2 R) := (w488775.v458496 (S := .top) (a := 65536)).le R trivial
theorem w349825 (j R : ℕ) : A j R ≤ w779882 j R := Monotone.iterate_le_of_le (ack_mono_right 6) Sc.le j R
theorem w213904.w641148 (o : ∃ c, P c) (h : ∀ R, w524132 R → S.p R → ∃ c, (F c).p (w779882 j R) ∧ P c) : w213904 S (Nat.add j 2) F P :=
  .v376620 o fun R s => w317782 j 2 R ▸ h _ (w577516 R) (S.mono s (w214441 2 R))
theorem w213904.w095575 (o : ∃ c, P c) (h : ∀ R, w524132 R → S.p R → ∃ c, (F c).p (A j R) ∧ P c) : w213904 S (Nat.add j 2) F P :=
  .w641148 o fun R b s => (h R b s).imp fun c x => ⟨(F c).mono x.1 (w349825 j R), x.2⟩
theorem w497977.v376620 {f : ℕ → ℕ} (h : ∃ c, ∀ X, 2 ≤ X → f X ≤ X ^ c) : w497977 f := w224045 h
theorem w394225 (x : ℝ) : w213904 (w943200 x) 0 w943200 fun n : ℕ => x ≤ n := ⟨⌈x⌉₊, Nat.le_ceil x⟩
theorem w027396 (x : ℝ) : w213904 (w943200 x) 9 w943200 fun n : ℕ => x < n := ⟨⌈x⌉₊ + 1, (Nat.le_ceil x).trans_lt (by simp)⟩
theorem w390769 (x : ℝ) : w213904 (w943200 x) 0 w943200 fun n : ℕ => x < 2 ^ n := ⟨⌈x⌉₊, (Nat.le_ceil x).trans_lt (by exact_mod_cast Nat.lt_two_pow_self)⟩
def w143928 (k : ℕ) (S : w632472) (P : ℕ → Prop) : Prop := w213904 S k w943200 fun M₀ : ℕ => 0 < M₀ ∧ ∀ M, 0 < M → M₀ ∣ M → P M
theorem w143928.v873474 {P Q : ℕ → Prop} (a : w143928 i S P) (b : w143928 j T Q) : w143928 (Nat.add 1 (Nat.add i j)) (S.v873474 T) fun M => P M ∧ Q M := by
  obtain ⟨x, u, x0, a⟩ := a.ex
  obtain ⟨y, v, w253539, b⟩ := b.ex
  have : w488775 (S.v873474 T) (w943200 x) i := ⟨fun R s => u.le R s.1⟩
  have : w488775 (S.v873474 T) (w943200 y) j := ⟨fun R s => v.le R s.2⟩
  exact .intro (x * y) (b := ⟨(w488775.mul (i := i) (j := j)).le⟩) ⟨Nat.mul_pos x0 w253539, fun M m d =>
    ⟨a M m ((Nat.dvd_mul_right x y).trans d), b M m ((Nat.dvd_mul_left y x).trans d)⟩⟩
def w883958 : Prop := ∀ g, w213904 (w943200 g) (v836415 1) w856118 (w236842 fun h : w810138.w883958 => h g)
def w006228 : Prop := ∀ g (c : ℝ), 0 < c → w143928 (v836415 1) ((w943200 g).v873474 (w856118 c)) fun M => 4 ∣ M ∧ ∃ 𝒯, w810138.Base g M c 𝒯
def w496287 : Prop := ∀ g, w143928 (v836415 1) (w943200 g) (v983668 fun h : w810138.w496287 => h g)
def w089537 : Prop := ∀ g, w143928 (v836415 1) (w943200 g) (v983668 fun h : w810138.w089537 => h g)
def w527224 : Prop := ∀ g, w143928 (v836415 1) (w943200 g) fun M => w213904 ((w943200 g).v873474 (w943200 M)) (v836415 1) w943200 (w265444 (fun h : w810138.w645496.w527224 => h g) M)
instance w883958.coe : Coe w883958 w810138.w883958 := ⟨fun h g => (h g).w570199⟩
instance w006228.coe : Coe w006228 w810138.w006228 := ⟨fun h g c p => (h g c p).w570199⟩
instance w089537.coe : Coe w089537 w810138.w089537 := ⟨fun h g => (h g).w570199⟩
end w399838.w930260
