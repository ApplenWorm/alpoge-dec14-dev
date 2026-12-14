module
public import P.M80188
public import P.M65484

@[expose] public section

namespace w439130.w056610
def w685127 : ℕ → ℕ := V.w618655.w126701 V.w214750.w958404
def w093235 : ℕ → ℕ := V.w618655.w126701 V.w214750.w888625
end w439130.w056610

noncomputable section
namespace w439130.w056610
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750

def w369756 (P : Pair) (m k : ℕ) {t N : ℕ} (u : Fin t → P.K) (f : Fin N → P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), (∀ q : ℚ, (q : P.K) ∈ O) → (∀ i, P.x i / P.x b ∈ O) →
    ∃ I : Fin P.n → Fin t, P.w965591 (u ∘ I) ≠ 0 ∧ (∀ i, f i / (P.x b ^ k * P.w965591 (u ∘ I) ^ m) ∈ O) ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u (I l)) = 1)

def w906782 (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop :=
  w260337 g P T ∧ m + k + N ≤ g ∧ ∀ i, w913216 g P.x (f i / P.w965591 (P.x ∘ T) ^ m)

def w461013 (g : ℕ) (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop :=
  ∃ t ≤ g, ∃ u : Fin t → P.K, (∀ l, w913216 g P.x (u l)) ∧ w369756 P m k u f

def w246659 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), w906782 g P T m k f → w461013 g P m k f →
    (∀ i, v992012 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w440010 P.x y →
      w536890 (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.w372658 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def w375652 (Q : ℕ → ∀ (P : Pair) (_ : ℕ), (Fin (P.n + 1) → P.K) → Prop) (A : ℕ → ℕ) (e : ℕ → ℕ → ℕ)
    (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K), w906782 g P T m 0 f →
    Q g P m f → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w440010 P.x y →
      w536890 (e g (finrank ℚ F)) (y ∘ T) ∨
        logHeight y / finrank ℚ F ≤ A g * P.w372658 y + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def v703907 (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop := (∃ j, P.g j = 1) ∧ ∀ i, P.w248041 m k (f i)

variable (G : ℕ → ℕ)

def w386600 : Prop := w246659 (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def w622430 : Prop := w246659 (w300917 G) fun g m d L => m * (L / d) + G (g + d)
def w910345 : Prop :=
  w375652 (fun g P m f => w461013 g P m 0 f) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def w625251 : Prop :=
  w375652 (fun g P m f => w461013 g P m 0 f) G (w300917 G) fun g d L => G g * (L / d) + G (g + d)
def w513902 : Prop :=
  w375652 (fun _ P m f => v703907 P m 0 f) (fun _ => 0) (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def w034800 : Prop :=
  ∀ (g b : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K), w906782 g P T m 0 f →
    w461013 g P m 0 f ∨ v703907 P m 0 f → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ b → |discr F| ≤ b →
      {y : Fin (P.M + 1) → F | w440010 P.x y ∧ ¬ w536890 (G g) (y ∘ T) ∧ P.w372658 y ≤ b}.encard ≤ G (g + b)

def w659322 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  f ≠ 0 → w798481.w360299 P T → w906782 g P T m k f → w461013 g P m k f →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧ Field.w133511 (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧
    0 < R ∧ (∀ a i, w913216 g P.x (u a i)) ∧ (∀ a, P.w965591 (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.w965591 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (w636813 : Fin m → InfinitePlace F → Fin n) (w348315 : Fin m → FinitePlace F → Fin n),
        w874488.w691286 k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.w965591 (u a)))
          (fun a i => z.val (u a i)) (w874488.w621167 P fun b => z.val (P.x b)) w636813 w348315

def w689394 : Prop := ∀ (g M : ℕ) (F : Type) [Field F] [NumberField F], M + finrank ℚ F ≤ g →
  {y : Fin (M + 1) → F | y 0 = 1 ∧ logHeight y ≤ g}.encard ≤ G g

def w752253 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), v703907 P m k f →
  w461013 (2 * (P.M + 1) ^ 2) P m k f
def w794688 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.w248041 m k (f i)) →
  ∃ g T, w906782 g P T m k f ∧ w461013 g P m k f
def w142954 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → v518328.w242247 G → v518328.w249398 G →
  w659322 G'
def w637777 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → Field.w659887 G → w659322 G →
  (w798481.w998252 G → w386600 G') ∧ (v879065.w363823 G → w622430 G')
def w610643 : Prop := ∀ G G', Lift G G' → w805659.w797880 G →
  (w386600 G → w910345 G') ∧ (w622430 G → w625251 G')
def w634635 : Prop := w752253 → ∀ G G', Lift G G' → w910345 G → w513902 G'
def w322523 : Prop := ∀ G G', Lift G G' → w689394 G'
def w584727 : Prop := ∀ G G', Lift G G' → w689394 G → w910345 G → w513902 G → w034800 G'
def w659653 : Prop := w794688 → ∀ G, (w386600 G → w620450) ∧ (w767388 G → w622430 G → w818979) ∧
  (w910345 G → w604355)

def v689195 : Prop := Computable w685127 ∧ w386600 w685127 ∧ w910345 w685127 ∧
  w513902 w685127 ∧ w034800 w685127
def w564828 : Prop := Computable w093235 ∧ w622430 w093235 ∧ w625251 w093235
def w198344 : Prop := v518328.w585111 → v518328.w085989 → w805659.w101074 → w011933 →
  w752253 → w142954 → w637777 → w610643 → w634635 → w322523 → w584727 →
    (w211980 → v689195) ∧ (w313652 → w564828)

end w439130.w056610
