module
public import P.M20338
public import P.M13448
public import P.M87019
public import P.M13991
public import P.M20707
public import P.M62785
public import P.M77345
public import P.M77891
public import P.M30142
public import P.M14243
public import P.M45733
public import P.M00175
public import P.M39433

@[expose] public section

namespace w000636

open w351061 w387988 Polynomial

def w746223 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := A d 0 + 5

def w984110 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 20 * A d 3 + 100

def w866912 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := 1000 * A d 49 + 5000

def w659094 (A : ℕ → ℕ → ℕ) (d k : ℕ) : ℕ :=
  w347580 (w323390 (w989483 (w746223 A))) d k

def w073900 (A : ℕ → ℕ → ℕ) (d k : ℕ) : ℕ :=
  w582947 (w984110 A) d k

def w102556 (A : ℕ → ℕ → ℕ) : ℕ := w982582 (w659094 A 1 3)

def w213008 (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := w971261 (fun n => w448917 A 1 n 0) n

def w322606 (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  w761218 (fun n => w448917 A 1 n 0) n

def w676597 (A : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  w311983 (w984110 A) k H

private theorem w139306 {A : ℕ → ℕ → ℕ} (hA : w043280 A) (d n : ℕ) {ε : ℝ}
    (h : 1 / ((n : ℝ) + 1) = ε) : w588642 d ε (A d n) :=
  h ▸ hA d n

theorem w502106 {a : ℕ → ℕ} (ha : ∀ d, w588642 d 1 (a d)) : w969473 (fun d => a d + 5) := by
  intro d
  have h := w772274 d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

theorem w247391 {a : ℕ → ℕ} (ha : ∀ d, w588642 d (1 / 4) (a d)) :
    w632994 (fun d => 20 * a d + 100) := by
  intro d
  have h := w720691 d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

theorem w464312 {a : ℕ → ℕ} (ha : ∀ d, w588642 d (1 / 50) (a d)) :
    w342834 (fun d => 1000 * a d + 5000) := by
  intro d
  have h := w992148 d (a d) (ha d)
  rw [Nat.abs_cast] at h
  push_cast
  exact h

variable {A : ℕ → ℕ → ℕ}

theorem w550226 (hA : w043280 A) : w969473 (w746223 A) :=
  w502106 (a := fun d => A d 0) fun d => w139306 hA d 0 (by norm_num)

theorem w203676 (hA : w043280 A) : w632994 (w984110 A) :=
  w247391 (a := fun d => A d 3) fun d => w139306 hA d 3 (by norm_num)

theorem w517291 (hA : w043280 A) : w342834 (w866912 A) :=
  w464312 (a := fun d => A d 49) fun d => w139306 hA d 49 (by norm_num)

theorem w082932 (hA : w043280 A) :
    w448579 (w659094 A) :=
  w440538
    (w756796 (w943451 (w550226 hA)))

theorem w888019 (hA : w043280 A) :
    w610869 (w073900 A) :=
  w989508 (w203676 hA)

theorem w498479 (hA : w043280 A) : w157527 (w102556 A) :=
  w662065 (w082932 hA 1 3 le_rfl)

theorem w458105 (hA : w043280 A) :
    w666079 (w448917 A) := w878005 hA

private theorem w464458 (hA : w043280 A) (n : ℕ) (hn : 3 ≤ n) :
    w344541 1 n 1 (w448917 A 1 n 0) :=
  w878005 hA 1 n 0 1 hn (by norm_num)

theorem w535432 (hA : w043280 A) : w713787 (w213008 A) :=
  w997370 (c := fun n => w448917 A 1 n 0) (w464458 hA)

theorem w852197 (hA : w043280 A) : w403014 (w322606 A) :=
  w435216 (c := fun n => w448917 A 1 n 0) (w464458 hA)

theorem w353441 (hA : w043280 A) :
    w070140 (w676597 A) :=
  w530845 (w203676 hA)

private theorem w444502 (hA : Computable₂ A) (n : ℕ) : Computable fun d => A d n :=
  hA.comp Computable.id (Computable.const n)

theorem w607514 (hA : Computable₂ A) : Computable (w746223 A) :=
  Primrec.nat_add.to_comp.comp (w444502 hA 0) (Computable.const 5)

theorem w436788 (hA : Computable₂ A) : Computable (w984110 A) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 20) (w444502 hA 3)) (Computable.const 100)

theorem w241111 (hA : Computable₂ A) : Computable (w866912 A) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 1000) (w444502 hA 49))
    (Computable.const 5000)

theorem w011743 (hA : Computable₂ A) :
    Computable₂ (w659094 A) :=
  w745622
    (w271983 (w116143 (w607514 hA)))

theorem w378758 (hA : Computable₂ A) :
    Computable₂ (w073900 A) :=
  w681164 (w436788 hA)

theorem w533163 (hA : Computable₂ A) :
    Computable fun n => w448917 A 1 n 0 := by
  have h : Computable fun n : ℕ => (fun p : ℕ × ℕ × ℕ => w448917 A p.1 p.2.1 p.2.2)
      ((1 : ℕ), n, (0 : ℕ)) :=
    (w369185 hA).comp
      ((Computable.const (1 : ℕ)).pair (Computable.id.pair (Computable.const (0 : ℕ))))
  exact h

theorem w274928 (hA : Computable₂ A) : Computable (w213008 A) :=
  w143260 (w533163 hA)

theorem w069559 (hA : Computable₂ A) : Computable (w322606 A) :=
  w815088 (w533163 hA)

theorem w146965 (hA : Computable₂ A) :
    Computable₂ (w676597 A) :=
  w296398 (w436788 hA)

theorem w739330 : w666918 := fun h d => by
  obtain ⟨a, ha⟩ := w369293 h
  exact ⟨_, w502106 ha d⟩

theorem w255838 : w333978 := fun hU => by
  obtain ⟨A, hA⟩ := w658315 hU
  exact ⟨fun d k hk => ⟨_, w888019 hA d k hk⟩,
    fun d k hk => ⟨_, w082932 hA d k hk⟩⟩

theorem w283589 : w969180 := fun hU => by
  obtain ⟨A, hA⟩ := w658315 hU
  exact ⟨_, w498479 hA⟩

theorem w603412 : w016303 := fun hU d n ε hn hε => by
  obtain ⟨A, hA⟩ := w658315 hU
  refine ⟨_, w878005 hA d n ⌈1 / ε⌉₊ ε hn ?_⟩
  have hN : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ ε * (⌈1 / ε⌉₊ : ℝ) := by
    calc (1 : ℝ) = ε * (1 / ε) := by field_simp
      _ ≤ ε * (⌈1 / ε⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hN hε.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem w967346 : w625066 := fun hU n hn => by
  obtain ⟨A, hA⟩ := w658315 hU
  exact ⟨_, w535432 hA n hn⟩

theorem w556662 : w907038 := fun hU n hn => by
  obtain ⟨A, hA⟩ := w658315 hU
  exact ⟨_, w852197 hA n hn⟩

theorem w520277 : w933436 := fun hU => by
  obtain ⟨A, hA⟩ := w658315 hU
  exact w097040 (w353441 hA)

theorem w207080 : w846928 := fun h d => by
  obtain ⟨a, ha⟩ := w369293 h
  exact ⟨_, w464312 ha d⟩

end w000636
