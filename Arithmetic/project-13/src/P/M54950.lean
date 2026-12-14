import P.M78262
import P.M62188
import P.M40786
import P.M70776

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466
open w357961.w080701.v645675 (v272779 w501155)
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open w439130.E.w999802 (w875686)

def v533259 (n : ℕ) : ℕ := 84 * n + 94 + w487940 2000 n

def w734085 : Prop := ∀ {A : v746865} (d : v622112 A), d.w339979 2000 →
    ∀ (n : ℕ) (J t : ℝ), 0 < n →
  10 ^ 6 * ((w487940 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (v533259 n * 530) ≤ J →
      5 * (2 * Real.log J + 4) ^ n ≤ √t →
  w181769.w370106 d (fun p _ _ _ 𝒥 => w560388.w071719 (p := p) 𝒥) n 10 2 (v533259 n)
      (v533259 n * 530) J t

def w124642 (t : ℝ) : ℕ := ⌈t ^ 7⌉₊
def v467792 {k : ℕ} (v : Fin k) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 1 / 2
def v333875 (t : ℝ) : ℝ≥0 := 2 + w124642 t / 2
def w469999 (η l : ℝ) : ℝ := lo η l * (v579514 η l - lo η l)
def w771743 (η l : ℝ) (j : ℕ) : ℝ := lo η l * √((2 * j + 1) * v489123 η)
def w053433 (t η l ν e r : ℝ) : ℝ := w469999 η l / (ν - 1) + 4 * e + w124642 t * e ^ 2 / ν + r *
    (w124642 t + 2)
def w349483 (t : ℝ) : ℝ := t⁻¹ ^ 5 / √t

structure w111917 (p n : ℕ) (t η l : ℝ) : Prop where
  par : w080701.w478944 p η l
  width : η = t⁻¹ ^ 2
  w641148 : 10 ^ 6 ≤ t
  order : (n : ℝ) ≤ t
  pow : t ^ 20 ≤ l

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p]

def w593731 (V : w630197 p) (t η l ν : ℝ) (q : ℤ → V.M.F) : Prop :=
  ∀ σ, w225675 (q σ) = ν ∧ (q σ).v463997 = 0 ∧
  ∀ g, g = w512847 p (fun v : Fin ⌈l⌉₊ => ((v : ℕ) : ℤ) + 1) (fun v => q (((v : ℕ) : ℤ) + 1)) σ →
    (⌈l⌉₊ * ν) ^ 2 - 2 * ⌈l⌉₊ * w469999 η l ≤ w225675 g ^ 2 ∧ dist g ((⌈l⌉₊ : ℝ≥0) • q σ) ≤ 3 * l / t

def v532100 {W : w630197 p} {n : ℕ} {l η : ℝ} (T : v298554 W n l η) (j : ℕ) (E₁ E₂ : w131897 → ZMod (p ^ n))
    (σ : ℤ) : W.M.F :=
  w501155 T j 1 (v642264 E₁ E₂ σ) E₂
end Prime

def w753329 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : w630197 p} (x y : V.M.F)
    (e c : ℝ), dist y x ≤ e →
  0 < c → c / 2 + e ≤ w225675 x → w225675 y / 2 - e ^ 2 / c ≤ w225675 x - dist ((1 / 2 : ℝ≥0) • y) x

def w553202 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : w630197 p} {n : ℕ} {t η l ν : ℝ}
    {q : ℤ → V.M.F},
  w111917 p n t η l → 2 ≤ ν → w593731 V t η l ν q → ∃ (γ : ℤ → V.M.F) (μ : ℝ), ∀ σ, w225675 (γ σ) = μ ∧
    dist (γ σ) (q σ) ≤ 3 / t ∧ ∀ a : Fin (w124642 t + 2) → V.M.F, (∀ v, (a v).v463997 = 0) →
      μ * (∑ v, (μ - dist (a v) (γ (v272779 _ v))) - w469999 η l / (ν - 1)) ≤
          w530770 (w512847 p (v272779 _) a σ) (γ σ)

def w937330 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : w630197 p} {n : ℕ}
    {t η l ν r e r₀ : ℝ} {q : ℤ → V.M.F}
  (y a : Fin (w124642 t + 2) → V.M.F) (σ : ℤ), w111917 p n t η l → 10 ≤ ν → w593731 V t η l ν q →
      e ≤ ν / 5 →
  (∀ v, w225675 (y v) = r ∧ dist (y v) (q (v272779 _ v)) ≤ e - 1 ∧ (a v).v463997 = 0 ∧
      dist (a v) (v467792 v • y v) ≤ r₀) →
  ∑ v, w225675 (a v) - w225675 (w512847 p (v272779 _) a σ) ≤ w053433 t η l ν e (2 * r₀)

def w895311 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : w630197 p} {k : ℕ}
    (z : Fin (k + 2) → V.M.F) (r : ℝ)
  (σ : ℤ), k + 2 ≤ p → (∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → w225675 (z v) ≤ r) →
      dist (w512847 p (v272779 _) z σ) (z 0 ⊞₂ z 1) ≤ k * r

def w850933 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {w103826 : w630197 p} {n j : ℕ} {t η l : ℝ}
    (S : w379801 w103826 n l η)
  {E₁ E₂ : w131897 → ZMod (p ^ n)}, w111917 p n t η l → j < n → w369767 (v908891 E₁ E₂) →
  w593731 S.W t η l (w771743 η l j) (v532100 S.T j E₁ E₂) ∧
    w593731 w103826 t η l (w771743 η l j) fun σ => S.v133105 (v532100 S.T j E₁ E₂ σ)

def v398553 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {w103826 : w630197 p} {n j : ℕ} {η l : ℝ}
    (S : w379801 w103826 n l η),
  w080701.w478944 p η l → w875686 S → j < n → Le (S.T.G j) (S.T.G (j + 1)) ∧
    (w762319 fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) ∧
    Le (fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E

def w267597 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {w103826 : w630197 p} {n j : ℕ} {η l : ℝ}
    (S : w379801 w103826 n l η)
  {E₁ E₂ : w131897 → ZMod (p ^ n)} (σ : ℤ), w080701.w478944 p η l → w875686 S → j < n →
      w369767 (v908891 E₁ E₂) →
  w530770 (v532100 S.T j E₁ E₂ σ) (v532100 S.T j E₁ E₂ 0 ⊞₂ v532100 S.T j E₁ E₂ (-1)) =
           2 * w771743 η l j ^ 2 - lo η l ^ 2 * v489123 η ∧
    dist (v532100 S.T j E₁ E₂ 0 ⊞₂ v532100 S.T j E₁ E₂ (-1)) ((2 : ℝ≥0) • v532100 S.T j E₁ E₂ σ) ^ 2 =
        2 * lo η l ^ 2 * v489123 η

def w679630 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {w103826 : w630197 p} {n j : ℕ} {t η l : ℝ}
    (S : w379801 w103826 n l η)
  {E₁ E₂ : w131897 → ZMod (p ^ n)} (σ : ℤ), w111917 p n t η l → w875686 S → j < n → w369767 (v908891 E₁ E₂) →
  dist ((v333875 t)⁻¹ • w512847 p (v272779 (w124642 t + 2)) (fun v => v467792 v • v532100 S.T j E₁ E₂ (v272779 _ v)) σ)
    (v532100 S.T j E₁ E₂ σ) ≤ 3 * lo η l * (w349483 t + t⁻¹ ^ 8)

def w336028 : Prop := ∀ {p n j : ℕ} {t η l ε : ℝ}, w111917 p n t η l → j < n → 0 ≤ ε → ε ≤
    2 * t⁻¹ ^ 5 →
  10 ≤ w771743 η l j ∧ lo η l * ε + 6 ≤ w771743 η l j / 5 ∧
    (w771743 η l j + lo η l * ε + 14) * w053433 t η l (w771743 η l j) (lo η l * ε + 6) 9 ≤
      (1 + 3 / √t) * lo η l ^ 2 * v489123 η

structure w386538 [K : v080436] (n : ℕ) (s : Sc) : Prop where
  order : 1 ≤ n
  exponent : 20 ≤ K.al
  ok : v080436.v364617 s

def w323191 : Prop := ∀ [v080436] {n : ℕ} {s : Sc} [w181769.w488775 (n : ℝ)] [w181769.w488775 ((10 : ℕ) : ℝ)],
    w386538 n s →
  ∀ p : w353565 10 s.J, w111917 p.1 n (v594492 s) (v066965 s) s.lam

def w809233 : Prop := ∀ [v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n j : ℕ} {s : Sc}
    [w181769.w488775 (n : ℝ)]
  [w181769.w488775 ((10 : ℕ) : ℝ)] [w181769.w488775 C] {𝒮 : w439130.w181769.w889322 A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : w439130.w181769.v232698 d 𝒮 j (w124642 (v594492 s) + 2) 1 ε₁ ε₂ D₁ D₂), d.w339979 C →
      w386538 n s → j < n →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ (y z : Fin (w124642 (v594492 s) + 2) → A.M.F) (R : ℕ) (r : ℝ),
      (R : ℝ) ≤ s.lam ^ 2 ∧
    (∀ v, A.w152852 (z v) ∧ w904492.w327685 (z v) R ∧ |(z v).v463997| ≤ 2 ∧ w225675 (y v) = r ∧
        dist (z v) (v467792 v • y v) ≤ 2 ∧
      dist (z v).w219048 (v467792 v • y v) ≤ 2) ∧
    ∑ v, d.D (z v) ≤ v333875 (v594492 s) * (lo (v066965 s) s.lam * (D₁ + D₂ + s.lam ^ 5)) ∧
    w953472 (ε₁ + ε₂ + s.w109547 1) fun p => ∀ v,
      dist (A.w420401 p.1 (y v)) ((𝒮 p).v133105 (U.x p v)) ≤ lo (v066965 s) s.lam * (ε₁ + ε₂) + 5

def w945898 : Prop := ∀ [v080436] {A : v746865} {d : v622112 A} {C : ℝ} {s : Sc}
    [w181769.w488775 ((10 : ℕ) : ℝ)] [w181769.w488775 C]
  {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) (hf : ∀ v, A.w152852 (z v)) (hz : ∀ v, w904492.w327685 (z v) R),
      d.w339979 C →
  v080436.v364617 s → 1 ≤ Q → (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ 2 * s.J → ∑ v, d.D (z v) ≤
      s.J ^ 4 →
  w953472 (2 * s.w109547 1) fun p : w353565 10 s.J => ∀ x : Fin k → (A.res p.1).M.F,
    dist (A.w420401 p.1 ((v645675.w220366 z R hf hz).v892529 (v385319 (Q, 1))))
      (w512847 (K := AlgebraicClosure (ZMod p.1)) p.1 (v272779 k) x Q) ≤ ∑ v,
               dist (A.w420401 p.1 (z v)) (x v) + 1

def w675465 : Prop := ∀ [v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n j Q : ℕ} {s : Sc}
    [w181769.w488775 (n : ℝ)]
  [w181769.w488775 ((10 : ℕ) : ℝ)] [w181769.w488775 C] {𝒮 : w439130.w181769.w889322 A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : w439130.w181769.v232698 d 𝒮 j (w124642 (v594492 s) + 2) 1 ε₁ ε₂ D₁ D₂), d.w339979 C → w386538 n s →
      j < n → 1 ≤ Q →
  Real.log Q ≤ 2 * s.J → ε₁ ≤ w485201 s 5 → ε₂ ≤ w485201 s 5 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ h,
    IsRat d h (s.lam ^ 4) (v333875 (v594492 s) * lo (v066965 s) s.lam *
        (D₁ + D₂ + v739766 s * Real.log Q + s.lam ^ 21)) ∧
    w953472 (ε₁ + ε₂ + 3 * s.w109547 1) fun p => dist (A.w420401 p.1 h)
      ((𝒮 p).v133105 (w512847 p.1 (v272779 _) (fun v => v467792 v • U.x p v) Q)) ≤
          v333875 (v594492 s) * (lo (v066965 s) s.lam * (ε₁ + ε₂) + 14)

def w338922 : Prop := ∀ [v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n j Q : ℕ} {s : Sc}
    [w181769.w488775 (n : ℝ)]
  [w181769.w488775 ((10 : ℕ) : ℝ)] [w181769.w488775 C] {𝒮 : w439130.w181769.w889322 A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : w439130.w181769.v232698 d 𝒮 j (w124642 (v594492 s) + 2) 1 ε₁ ε₂ D₁ D₂), d.w339979 C → w386538 n s →
  (∀ p, w875686 (𝒮 p)) → j < n → 1 ≤ Q → Real.log Q ≤ 2 * s.J → ε₁ ≤ w485201 s 5 → ε₂ ≤ w485201 s 5 → D₁ ≤
      s.J ^ 2 / 2 →
  D₂ ≤ s.J ^ 2 / 2 → ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + v739766 s * Real.log Q + s.lam ^ 21) ∧
    w953472 (ε₁ + ε₂ + 3 * s.w109547 1) fun p => dist (A.w420401 p.1 w) ((𝒮 p).v133105
      ((𝒮 p).T.w950745 j 1 (v642264 (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p))) ≤
          ε₁ + ε₂ + 7 / 2 * w349483 (v594492 s)

def v067995 : Prop := ∀ [v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n j : ℕ} {s : Sc}
    [w181769.w488775 (n : ℝ)]
  [w181769.w488775 ((10 : ℕ) : ℝ)] [w181769.w488775 C] (𝒮 : w439130.w181769.w889322 A n 10 s) (z ε₁ ε₂ D₁ D₂ : ℝ),
      d.w339979 C →
  w386538 n s → (∀ p, w875686 (𝒮 p)) → j < n → 30 * s.w637976 n 10 ≤ z → z ≤ 2 * s.J → ε₁ ≤ w485201 s 5 →
      ε₂ ≤ w485201 s 5 →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
  w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) (z / 2 + s.w637976 n 10) ε₁ D₁ →
  w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (w288375 z)) ε₂ D₂ →
  w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (ε₁ + ε₂ + 4 * w349483 (v594492 s))
    (D₁ + D₂ + v739766 s * Real.log (w288375 z) + s.lam ^ 219)

def w363463 : Prop := ∀ [K : v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n : ℕ} {s : Sc}
    [w181769.w488775 (n : ℝ)]
  [w181769.w488775 ((10 : ℕ) : ℝ)] [w181769.w488775 C] (𝒮 : w439130.w181769.w889322 A n 10 s), d.w339979 C →
      w999802.v732368 n 6 s →
  (∀ p, w875686 (𝒮 p)) → ∀ j ≤ n, ∀ z : ℝ, s.w637976 n 10 ≤ z → z ≤ 30 * s.w637976 n 10 →
  w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.G j) z (2 * w485201 s 6) (s.lam ^ 256)

def w247857 : Prop := ∀ [K : v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n : ℕ} {s : Sc}
    [w181769.w488775 (n : ℝ)]
  [w181769.w488775 ((10 : ℕ) : ℝ)] [w181769.w488775 C] (𝒮 : w439130.w181769.w889322 A n 10 s), d.w339979 C →
      w999802.v732368 n 6 s →
  (∀ p, w875686 (𝒮 p)) → 5 * (2 * Real.log s.J + 4) ^ n ≤ √(v594492 s) → ∀ j ≤ n, ∀ z : ℝ,
      10 * s.w637976 n 10 ≤ z →
  z ≤ 2 * s.J → w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.G j) z
    ((5 * (2 * Real.log s.J + 4) ^ j - 4) * w349483 (v594492 s))
    (v739766 s * j * z + (2 * (2 * Real.log s.J + 4) ^ j - 1) * s.lam ^ 256)

def w252970 : Prop := w553202 → w753329 → w937330
def w918896 : Prop := v398553 → w267597
def w625785 : Prop := w553202 → w753329 → w895311 → w850933 → w267597 → w679630
def w601711 : Prop := w323191 → w809233 → w945898 → w850933 → w937330 → w336028 →
    w675465
def w503505 : Prop := w323191 → w675465 → w679630 → w338922
def w246042 : Prop := w338922 → v067995
def w272270 : Prop :=
  w999802.w826989 → w999802.w189056 → w999802.w893764 → w999802.w625417 → w363463
def w817868 : Prop := w363463 → v067995 → w247857

theorem w743475 (num : w999802.w826989) (zero : w999802.w189056) (succ : w999802.w893764)
    (small : w999802.w625417) (w755921 : w753329) (test : w553202) (two : w895311)
    (lines : w850933)
    (cons : v398553) (w898510 : w336028) (w654594 : w323191) (w351979 : w809233)
    (red : w945898)
    (w316019 : w252970) (w141923 : w918896) (w286316 : w625785) (w482450 : w601711)
    (fibre : w503505)
    (w263080 : w246042) (least : w272270) (sizes : w817868) : w247857 :=
  sizes (least num zero succ small) (w263080
      (fibre w654594 (w482450 w654594 w351979 red lines (w316019 test w755921) w898510)
    (w286316 test w755921 two lines (w141923 cons))))

end w439130.E.w969710
