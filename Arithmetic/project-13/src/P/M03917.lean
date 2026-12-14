import P.M31223
import P.M21928

section

open scoped ENNReal
namespace w439130.w906888
open w357961 v747052

section w562682
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}

omit [Fintype n] in
theorem w123822 (t : Matrix κ ι R) : w499643 n t = w869914 n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [w499643, w869914, h]
  · simp [w499643, w869914, h, Ne.symm h]

omit [Fintype n] in
theorem w623961 (t : Matrix κ ι R) :
    w869914 n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [w869914, Matrix.kroneckerMap_apply]
  · simp [w869914, Matrix.kroneckerMap_apply, h, Ne.symm h]

theorem w798654 [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    w869914 n (s * t) = w869914 n s * w869914 n t := by
  rw [w623961, w623961, w623961, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]

omit [Fintype n] in
theorem w972361 [DecidableEq ι] : w869914 n (1 : Matrix ι ι R) = 1 := by
  rw [w623961, Matrix.one_kronecker_one]

theorem w429442 [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R}
    (h : s * t = 1) :
    w869914 n s * w869914 n t = 1 := by
  rw [← w798654, h, w972361]
end w562682

section Flat
variable {R : Type} [CommRing R] {M : v747052 R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι]
  [Fintype κ]

def w917783 (n : Type) [Fintype n] (U : M.Sub Unit) : (M.v440608 n).Sub Unit :=
  flat.symm (U.pow (Unit × n))

theorem w724418 (U : M.Sub Unit) : flat ((w917783 n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => w799330.trans <|
      (Sub.v998217 (M := M.v440608 n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (w542783 (B := U.pow (Unit × n))).trans Sub.v998217).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩
      Sub.v998217.symm

theorem w046031 (A : (M.v440608 n).Sub ι) (B : (M.v440608 n).Sub κ) :
    flat (A.w530411 B) = ((flat A).w530411 (flat B)).v663963
        (w996693 R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => w799330.trans <|
      (Sub.w509559 (M := M.v440608 n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.w336600.trans Sub.w509559)

omit [Fintype ι] in
theorem w057119 [DecidableEq ι] (e : κ ≃ ι) : w996693 R e.symm * w996693 R e = 1 := by
  rw [w970506, e.self_comp_symm, w382120]
end Flat

end w439130.w906888

end

section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w439130.w906888
open w357961 v747052

section w816080
variable {n : Type} [Fintype n] [Nonempty n]

theorem w844085 : (Fintype.card n : ℝ≥0∞) ≠ 0 := by
  simp [Fintype.card_ne_zero]

omit [Nonempty n] in
theorem w476122 : (Fintype.card n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _

omit [Nonempty n] in
theorem w037157 {a : ℝ≥0∞} : a / Fintype.card n = 0 ↔ a = 0 := by
  simp [ENNReal.div_eq_zero_iff]

theorem w085897 {a : ℝ≥0∞} : a / Fintype.card n ≠ ∞ ↔ a ≠ ∞ := by
  simp [ENNReal.div_eq_top, w844085 (n := n)]

theorem w398662 (a : ℝ≥0∞) : (Fintype.card n : ℝ≥0∞) * (a / Fintype.card n) = a :=
  ENNReal.mul_div_cancel w844085 w476122

theorem w481825 {α : Type} {l : Filter α} {f : α → ℝ≥0∞} :
    Tendsto (fun x => f x / Fintype.card n) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    simpa [w398662] using ENNReal.Tendsto.const_mul h
        (Or.inr (w476122 (n := n)))
  · intro h
    simpa using ENNReal.Tendsto.div_const h (Or.inr (w844085 (n := n)))
end w816080

section w961244
variable (N : w961244.{0} ℤ) (n : Type) [Fintype n] [Nonempty n]

def w120074 {ι : Type} [Fintype ι] (A B : (N.tov747052.v440608 n).Sub ι) : ℝ≥0∞ :=
  N.rel (flat A) (flat B) / Fintype.card n

omit [Nonempty n] in
theorem w446551 : w433160 (N.tov747052.v440608 n) (w120074 N n) where
  w644840 h := by rw [w120074, N.w644840 (flat.monotone h), ENNReal.zero_div]
  w961613 A B := by rw [w120074, w120074, OrderIso.map_inf, N.w961613]
  rel_add h h' := by
    rw [w120074, w120074, w120074, N.rel_add (flat.monotone h) (flat.monotone h'),
        ENNReal.add_div]
  rel_map t A B := by rw [w120074, w120074, OrderIso.map_sup, w933898, w624433, N.rel_map]

def w961244.v440608 : w961244.{0} ℤ where
  tow924590 := w924590.v376620 (N.tov747052.v440608 n) (w120074 N n) (w446551 N n)
  strict h := flat.le_iff_le.1 (N.strict (w037157.1 h))
  complete :=
    { up := fun A mono fin => by
        have w861866 : (⨆ k, N.rel (flat (A k)) (flat (A 0))) ≠ ∞ :=
          (w085897 (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.up (fun k => flat (A k)) (flat.monotone.comp mono) w861866
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (flat.symm B)) (flat (A k)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact w481825.2 hB
      down := fun A anti fin => by
        have w861866 : (⨆ k, N.rel (flat (A 0)) (flat (A k))) ≠ ∞ :=
          (w085897 (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.down (fun k => flat (A k))
            (flat.monotone.comp_antitone anti) w861866
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (A k)) (flat (flat.symm B)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact w481825.2 hB }

end w961244

section Equiv
variable (N : w738040.{0} ℤ) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w738040.w417227 (e : κ ≃ ι) {X : N.tov747052.Sub κ} (hX : X ∈ N.L κ) :
    X.v663963 (w996693 ℤ e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (w057119 e)).2 X hX

theorem w738040.w884176 (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, w738040.w417227 N e X.2⟩).1 =
        (N.shift s κ X).1.v663963 (w996693 ℤ e) := by
  classical
  exact (N.w000929 s _ _ (w057119 e) X).2

theorem w738040.w673077 (s : ℝ) {X Y : N.tov747052.Sub ι} (h : X = Y) (hX : X ∈ N.L ι)
    (hY : Y ∈ N.L ι) :
    (N.shift s ι ⟨X, hX⟩).1 = (N.shift s ι ⟨Y, hY⟩).1 := by
  subst h; rfl
end Equiv

section w738040
variable (N : w738040.{0} ℤ) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

def w009464 (ι : Type) [Fintype ι] : Sublattice ((N.tov747052.v440608 n).Sub ι) where
  carrier := {A | flat A ∈ N.L (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (N.L _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (N.L _).infClosed hA hB

omit [DecidableEq n] [Nonempty n] in
theorem w423951 {ι : Type} [Fintype ι] {A : (N.tov747052.v440608 n).Sub ι} :
    A ∈ w009464 N n ι ↔ flat A ∈ N.L (ι × n) := Iff.rfl

def w940186 (ι : Type) [Fintype ι] : w009464 N n ι ≃o N.L (ι × n) where
  toFun A := ⟨flat A.1, A.2⟩
  invFun B := ⟨flat.symm B.1, by
    show flat (flat.symm B.1) ∈ N.L (ι × n)
    rw [OrderIso.apply_symm_apply]
    exact B.2⟩
  left_inv A := Subtype.ext (flat.symm_apply_apply A.1)
  right_inv B := Subtype.ext (flat.apply_symm_apply B.1)
  map_rel_iff' := flat.le_iff_le

def w744357 (s : ℝ) (ι : Type) [Fintype ι] : w009464 N n ι ≃o w009464 N n ι :=
  (w940186 N n ι).trans ((N.shift s (ι × n)).trans (w940186 N n ι).symm)

variable {N n}

omit [DecidableEq n] [Nonempty n] in
theorem w474662 (s : ℝ) {ι : Type} [Fintype ι] (A : w009464 N n ι) :
    flat (w744357 N n s ι A).1 = (N.shift s (ι × n) ⟨flat A.1, A.2⟩).1 :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem w392889 (s : ℝ) {ι : Type} [Fintype ι] (A : w009464 N n ι) :
    w940186 N n ι (w744357 N n s ι A) = N.shift s (ι × n) (w940186 N n ι A) :=
  (w940186 N n ι).apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem w913261 (ι : Type) [Fintype ι] : flat ((w917783 n N.o).pow ι) = N.o.pow (ι × n) :=
  w724418 N.o

variable (N n) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem w052311 (ι : Type) [Fintype ι] : (w917783 n N.o).pow ι ∈ w009464 N n ι := by
  rw [w423951, w913261]
  exact N.w217317 _

omit [DecidableEq n] in
theorem w153487 (A : (N.tov747052.v440608 n).Sub ι) (hA : A ∈ w009464 N n ι) :
    w120074 N.tow961244 n A ((w917783 n N.o).pow ι) ≠ ∞ ∧
        w120074 N.tow961244 n ((w917783 n N.o).pow ι) A ≠ ∞ := by
  rw [w120074, w120074, w913261, w085897, w085897]
  exact N.fin _ hA

omit [DecidableEq n] [Nonempty n] in
theorem w633476 (t : Matrix κ ι ℤ) (A : (N.tov747052.v440608 n).Sub ι) (hA : A ∈ w009464 N n ι)
    (B : (N.tov747052.v440608 n).Sub κ) (hB : B ∈ w009464 N n κ) : A ⊓ B.v663963 t ∈ w009464 N n ι := by
  rw [w423951, OrderIso.map_inf, w624433]
  exact N.w911396 _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem w125420 (t : Matrix κ ι ℤ) (A : (N.tov747052.v440608 n).Sub ι) (hA : A ∈ w009464 N n ι)
    (B : (N.tov747052.v440608 n).Sub κ) (hB : B ∈ w009464 N n κ) : A.map t ⊔ B ∈ w009464 N n κ := by
  rw [w423951, OrderIso.map_sup, w933898]
  exact N.w429455 _ _ hA _ hB

omit [Nonempty n] in
theorem w973507 [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ w009464 N n ι, A.map t ∈ w009464 N n κ) ∧ ∀ A ∈ w009464 N n ι,
        A.v663963 s ∈ w009464 N n κ := by
  refine ⟨fun A hA => ?_, fun A hA => ?_⟩
  · rw [w423951, w933898]
    exact (N.map_mem' _ _ (w429442 h)).1 _ hA
  · rw [w423951, w624433]
    exact (N.map_mem' _ _ (w429442 h)).2 _ hA

omit [DecidableEq n] [Nonempty n] in
theorem w302636 (A : (N.tov747052.v440608 n).Sub ι) (hA : A ∈ w009464 N n ι)
    (B : (N.tov747052.v440608 n).Sub κ)
    (hB : B ∈ w009464 N n κ) : A.w530411 B ∈ w009464 N n (ι ⊕ κ) := by
  rw [w423951, w046031]
  exact w738040.w417227 N _ (N.w529293 _ hA _ hB)

omit [DecidableEq n] in
theorem w323798 (A : ℕ → (N.tov747052.v440608 n).Sub ι) (B : (N.tov747052.v440608 n).Sub ι)
    (hA : ∀ k, A k ∈ w009464 N n ι)
    (hB : Tendsto (fun k => w120074 N.tow961244 n (A k) B + w120074 N.tow961244 n B (A k)) atTop (𝓝 0)) :
    B ∈ w009464 N n ι := by
  refine N.closed (fun k => flat (A k)) (flat B) hA ((w481825 (n := n)).1 ?_)
  simpa only [w120074, ENNReal.add_div] using hB

omit [DecidableEq n] [Nonempty n] in
theorem w344199 (s t : ℝ) (ι : Type) [Fintype ι] (A : w009464 N n ι) :
    w744357 N n (s + t) ι A = w744357 N n s ι (w744357 N n t ι A) :=
  (w940186 N n ι).injective <| by rw [w392889, w392889, w392889,
                                    N.shift_add]

omit [DecidableEq n] [Nonempty n] in
theorem w557444 (s : ℝ) (ι : Type) [Fintype ι] (A B : w009464 N n ι) :
    w120074 N.tow961244 n (w744357 N n s ι A).1 (w744357 N n s ι B).1 =
        w120074 N.tow961244 n A.1 B.1 := by
  rw [w120074, w120074, w474662, w474662, N.w067730]

omit [DecidableEq n] in
theorem w704793 (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    (w917783 n N.o).pow ι ≤ (w744357 N n s ι ⟨_, w052311 N n ι⟩).1 ∧
      w120074 N.tow961244 n (w744357 N n s ι ⟨_, w052311 N n ι⟩).1 ((w917783 n N.o).pow ι) =
        ENNReal.ofReal (s * Fintype.card ι) := by
  have e : (N.shift s (ι × n) ⟨flat ((w917783 n N.o).pow ι), w052311 N n ι⟩).1 =
      (N.shift s (ι × n) ⟨N.o.pow (ι × n), N.w217317 (ι × n)⟩).1 :=
          w738040.w673077 N s (w913261 ι) _ _
  refine ⟨flat.le_iff_le.1 ?_, ?_⟩
  · rw [w474662, e, w913261]
    exact (N.w415033 s (ι × n) hs).1
  · rw [w120074, w474662, e, w913261, (N.w415033 s (ι × n) hs).2, Fintype.card_prod,
        Nat.cast_mul,
      ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right w844085 w476122]

omit [DecidableEq n] [Nonempty n] in
theorem w215034 (s : ℝ) (t : Matrix κ ι ℤ) (A : w009464 N n ι) (B : w009464 N n κ) :
    (w744357 N n s κ ⟨_, w125420 N n t A.1 A.2 B.1 B.2⟩).1 =
      (w744357 N n s ι A).1.map t ⊔ (w744357 N n s κ B).1 := flat.injective <| by
  rw [w474662]
  refine (w738040.w673077 N s (by rw [OrderIso.map_sup, w933898]) _
    (N.w429455 (w869914 n t) _ A.2 _ B.2)).trans
    ((N.w939556 s (w869914 n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_sup, w933898, w474662, w474662]

omit [DecidableEq n] [Nonempty n] in
theorem w209733 (s : ℝ) (t : Matrix κ ι ℤ) (A : w009464 N n ι) (B : w009464 N n κ) :
    (w744357 N n s ι ⟨_, w633476 N n t A.1 A.2 B.1 B.2⟩).1 =
      (w744357 N n s ι A).1 ⊓ (w744357 N n s κ B).1.v663963 t := flat.injective <| by
  rw [w474662]
  refine (w738040.w673077 N s (by rw [OrderIso.map_inf, w624433]) _
    (N.w911396 (w869914 n t) _ A.2 _ B.2)).trans
    ((N.w050510 s (w869914 n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_inf, w624433, w474662, w474662]

omit [Nonempty n] in
theorem w223697 (r : ℝ) [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ)
    (h : t * s = 1)
    (A : w009464 N n ι) :
    (w744357 N n r κ ⟨_, (w973507 N n t s h).1 A.1 A.2⟩).1 =
        (w744357 N n r ι A).1.map t ∧
      (w744357 N n r κ ⟨_, (w973507 N n t s h).2 A.1 A.2⟩).1 =
          (w744357 N n r ι A).1.v663963 s := by
  have h' := w429442 (n := n) h
  refine ⟨flat.injective ?_, flat.injective ?_⟩
  · rw [w474662]
    refine (w738040.w673077 N r (w933898 t A.1) _ ((N.map_mem' _ _ h').1 _ A.2)).trans
      ((N.w000929 r _ _ h' ⟨flat A.1, A.2⟩).1.trans ?_)
    rw [w933898, w474662]
  · rw [w474662]
    refine (w738040.w673077 N r (w624433 s A.1) _ ((N.map_mem' _ _ h').2 _ A.2)).trans
      ((N.w000929 r _ _ h' ⟨flat A.1, A.2⟩).2.trans ?_)
    rw [w624433, w474662]

omit [DecidableEq n] [Nonempty n] in
theorem w295211 (r : ℝ) (A : w009464 N n ι) (B : w009464 N n κ) :
    (w744357 N n r (ι ⊕ κ) ⟨_, w302636 N n A.1 A.2 B.1 B.2⟩).1 =
      (w744357 N n r ι A).1.w530411 (w744357 N n r κ B).1 := flat.injective <| by
  rw [w474662]
  refine (w738040.w673077 N r (w046031 A.1 B.1) _
    (w738040.w417227 N _ (N.w529293 (flat A.1) A.2 (flat B.1) B.2))).trans
    ((w738040.w884176 N r (Equiv.sumProdDistrib ι κ n).symm
      ⟨_, N.w529293 (flat A.1) A.2 (flat B.1) B.2⟩).trans ?_)
  rw [N.w131193 r ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩, w046031, w474662, w474662]

def w738040.v440608 : w738040.{0} ℤ where
  tow961244 := w961244.v440608 N.tow961244 n
  o := w917783 n N.o
  L := w009464 N n
  w217317 := w052311 N n
  fin := w153487 N n
  w911396 := w633476 N n
  w429455 := w125420 N n
  map_mem' := w973507 N n
  w529293 := w302636 N n
  closed := w323798 N n
  shift := w744357 N n
  shift_add := w344199 N n
  w067730 := w557444 N n
  w415033 := w704793 N n
  w939556 := fun s {_ _} [_] [_] t A B => w215034 N n s t A B
  w050510 := fun s {_ _} [_] [_] t A B => w209733 N n s t A B
  w000929 := fun r {_ _} [_] [_] [_] t s h A => w223697 N n r t s h A
  w131193 := fun r {_ _} [_] [_] A B => w295211 N n r A B

end w738040

end w439130.w906888

end

end
