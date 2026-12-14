import P.M29951
import P.M63122

section

open scoped NNReal ENNReal BigOperators
open Polynomial
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w860690
open v747052 v747052.Sub v556251 w904492 w645948

variable (A : v166225) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w536965 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.w199037 ℓ S).map t ≤ A.B.w199037 ℓ (S.map (w837720 A.F t)) := by
  have h := A.B.w432884 ℓ (w837720 (𝓞 A.F) t) S
  rwa [A.B.w687794, show v341367 (w837720 (𝓞 A.F) t) =
      w837720 A.F t by ext k i; simp [v341367, w837720]] at h

theorem w557385 : A.B.w199037 ℓ (⊤ : A.M.Sub ι) = (A.v132842 ℓ).T.o.pow ι :=
  w257410.w465640 (A.B.w087250 ℓ ⊤).1 w257410.w891229 (A.B.w087250 ℓ ⊤).1.2.1 (by
    rw [(A.B.w087250 ℓ ⊤).2, w257410.w846521, w322504.w038050, A.v296260, mul_one])

theorem w826002 {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.B.w199037 ℓ (s.inf fun j => (S j).v663963 (w837720 A.F (t j))) =
      (A.v132842 ℓ).T.o.pow ι ⊓ s.inf fun j => (A.B.w199037 ℓ (S j)).v663963 (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w557385 A ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.B.w373948, ih, inf_assoc,
        inf_comm (s.inf _)]

open Classical in
theorem w983020 (U : ι → A.M.Sub Unit) : A.B.w199037 ℓ (w904492.w264436 U) =
    Finset.univ.inf fun j => (A.B.w199037 ℓ (U j)).v663963 fun (_ : Unit) i => if i =
        j then 1 else 0 := by
  have h := w826002 A ℓ Finset.univ (fun j : ι => w051120 ℤ fun _ : Unit => j) U
  simp only [show ∀ j : ι, w837720 A.F (w051120 ℤ fun _ : Unit => j) = w051120 A.F fun _ : Unit => j from
    fun j => w008080 (Int.castRingHom A.F) _] at h
  rw [show w904492.w264436 U = Finset.univ.inf fun j => (U j).v663963 (w051120 A.F fun _ : Unit => j) from
    (Finset.inf_univ_eq_iInf _).symm, h]
  refine inf_eq_right.2 fun x hx => v998217.2 fun j => ?_
  have := (A.B.w087250 ℓ (U j)).1.2.1 (w004256.1
      (w942522.1 hx j (Finset.mem_univ j)))
  rwa [w972527] at this

theorem w892656 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.w752167 t S ≠ ∞) :
    A.B.w546686 ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem w408247 (u : ℤ) (e : ℕ) : w837720 A.F (ev u e) = w781849 ((u : A.F), 1) e := by
  ext k i
  simp [w781849]

theorem w325762 (n : ℕ) : w837720 A.F (shift n) = w165934 X n n := by
  ext r i
  simp [w358414]

theorem w791793 (n e : ℕ) : w837720 A.F (trunc ℤ n e) = trunc A.F n e := by
  ext r i
  simp [trunc]

variable {A ℓ} {u : ℤ} (hu : u ≠ 0) {e n : ℕ}
include hu

theorem w236813 (Γ : A.M.Sub (Fin e))
    (hlg : w322504.w553964 (Γ.map (w837720 A.F (ev u e))) = w322504.w553964 (Γ.map (w837720 A.F (ev 0 e)))) (n : ℕ) :
    (A.v132842 ℓ).T.rel (A.B.w199037 ℓ (Γ.map (w837720 A.F (ev u e)))) ((A.B.w199037 ℓ Γ).map (ev u e) ⊔
      (A.v132842 ℓ).T.w857491 (n * padicValInt ℓ u) (A.B.w199037 ℓ (Γ.map (w837720 A.F (ev u e))))) ≤
      n * A.B.w546686 ℓ (ev 0 e) Γ := by
  have hΓ := (A.B.w087250 ℓ Γ).1
  refine (w001949 (A.B.w087250 ℓ _).1.1 ((A.v132842 ℓ).T.w944867 _ _ hΓ.1)
      (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [w868088 (A.B.w087250 ℓ _).1 (A.B.w087250 ℓ (Γ.map (w837720 A.F (ev 0 e)))).1
    (by rw [(A.B.w087250 ℓ _).2, (A.B.w087250 ℓ _).2, hlg]) (w536965 A ℓ _ Γ) (w536965 A ℓ _ Γ)
    (Nat.cast_nonneg _)
    (le_antisymm (sup_le (w287448 (A.B.w282760 ℓ) hu (w770516 u) hΓ.2.1) le_sup_right)
      (sup_le (w287448 (A.B.w282760 ℓ) hu
          (fun k i => dvd_sub_comm.1 (w770516 u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.v132842 ℓ).T.w895721 _ le_sup_left

theorem w137944 {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)}
    (w513829 : Γ.map (w837720 A.F (trunc ℤ n e)) ≤ H) :
    (A.B.w199037 ℓ Γ).map (ev u e) ≤ (A.B.w199037 ℓ H).map (ev u n) ⊔
      (A.v132842 ℓ).T.w857491 (n * padicValInt ℓ u) ((A.v132842 ℓ).T.o.pow Unit) := by
  rw [← w775813]
  refine (w287448 (A.B.w282760 ℓ) (pow_ne_zero n hu) (w695378 u n)
    (A.B.w087250 ℓ Γ).1.2.1).trans (sup_le_sup_right ?_ _)
  rw [← Sub.v708928]
  exact v146988 _ ((w536965 A ℓ _ Γ).trans ((A.B.w199037 ℓ).mono w513829))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.v132842 ℓ).T.Sub Unit}
  (w577662 : ∀ i : ℕ, (A.v132842 ℓ).T.w857491 (i * padicValInt ℓ u) (A.B.w199037 ℓ (U i)) ≤ 𝔫)
include mono top w577662

theorem w062021 {H : A.M.Sub (Fin n)} (hN : H.map (w837720 A.F (shift n)) ≤ H) :
    (A.v132842 ℓ).T.rel ((A.B.w199037 ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * w322504.w553964 (M := A.M) (H ⊓ w264436 fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * w322504.w553964 H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ w264436 fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ :=
      funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, w800802, inf_top_eq]
  have low : (A.v132842 ℓ).T.w857491 (padicValInt ℓ (u ^ n)) ((A.v132842 ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [w775813, ← w557385 A ℓ, ← top]
    exact w577662 n
  have h := w601561 (H := fun i => A.B.w199037 ℓ (F i)) (Z := 𝔫.v663963 (ev u n))
      (q := padicValInt ℓ u)
    (fun i => (A.B.w087250 ℓ _).1)
    (fun i => (A.B.w199037 ℓ).mono (inf_le_inf_left H (w096462 fun j => mono (by omega)))) ?_
        (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.B.w087250 ℓ _).2, (A.B.w087250 ℓ _).2, last, ← w924590.v817723] at h
  · refine ((A.B.w199037 ℓ).mono inf_le_right).trans (w122697.1 ?_)
    rw [w983020]
    refine w342063 _ _ fun j => ?_
    rw [w606511, A.B.w282760 ℓ _ (A.B.w087250 ℓ _).1.1 _ (pow_ne_zero _ hu), w775813]
    exact w577662 j
  · have pure := (A.B.w087250 ℓ (F (i + 1))).1
    rw [← A.B.w282760 ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (v047842 _ _ _).trans (sup_le_sup ((w536965 A ℓ _ _).trans ((A.B.w199037 ℓ).mono ?_))
        (w122697.1 ?_))
    · refine (v101918 _ _ _).trans (inf_le_inf hN ?_)
      rw [w325762]
      exact w007450 U n i
    · rw [Sub.v708928]
      refine (w287448 (A.B.w282760 ℓ) (pow_ne_zero n hu) (w252765 u) pure.2.1).trans ?_
      rwa [w679744, bot_sup_eq]

theorem w932121 {Γ : A.M.Sub (Fin e)}
    (hlg : w322504.w553964 (Γ.map (w837720 A.F (ev u e))) = w322504.w553964 (Γ.map (w837720 A.F (ev 0 e))))
    {H : A.M.Sub (Fin n)} (w513829 : Γ.map (w837720 A.F (trunc ℤ n e)) ≤ H)
    (hN : H.map (w837720 A.F (shift n)) ≤ H) :
    (A.v132842 ℓ).T.rel (A.B.w199037 ℓ (Γ.map (w837720 A.F (ev u e)))) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * w322504.w553964 (M := A.M) (H ⊓ w264436 fun j : Fin n => U j)) ≤
      n * A.B.w546686 ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * w322504.w553964 H) := by
  have low : (A.v132842 ℓ).T.w857491 (n * padicValInt ℓ u) ((A.v132842 ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← w557385 A ℓ, ← top]
    exact w577662 n
  have pure := (A.B.w087250 ℓ (Γ.map (w837720 A.F (ev u e)))).1
  have mid : (A.B.w199037 ℓ Γ).map (ev u e) ⊔
      (A.v132842 ℓ).T.w857491 (n * padicValInt ℓ u) (A.B.w199037 ℓ (Γ.map (w837720 A.F (ev u e)))) ≤
      (A.v132842 ℓ).T.w857491 (n * padicValInt ℓ u) ((A.v132842 ℓ).T.o.pow Unit) ⊔ (A.B.w199037 ℓ H).map (ev u n) :=
    sup_le ((w137944 hu w513829).trans_eq (sup_comm _ _))
      (((w369498 _ pure.1 w909028).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.v132842 ℓ).T.w473026 mid 𝔫
  rw [w924590.w513545 _ low] at h₂
  refine (add_le_add (((A.v132842 ℓ).T.w668624 _ _ 𝔫).trans
    (add_le_add (w236813 hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (w062021 hu mono top w577662 hN)

omit hu mono top w577662

variable {k : ℕ} (E : A.B.w494126 k)

theorem w797744 (e : ℕ) : A.B.tow058570.v968609 (E.w915440 e) :=
  (E.w686196 (fun v => (E.fin v).2) e e).2

theorem w239019 (e n : ℕ) : (E.w915440 e).map (w837720 A.F (trunc ℤ n e)) ≤ (E.w629235 e).w324956 1 n := by
  refine le_iSup_of_le e ?_
  rw [w593872, w814341, w791793]
  exact v146988 _ (E.w194391 le_rfl)

theorem w371211 {u : ℤ} (h : E.w932892 ((u : A.F), 1)) (e : ℕ) :
    w322504.w553964 ((E.w915440 e).map (w837720 A.F (ev u e))) = E.w687699 e := by
  rw [w408247]
  exact E.w371211 h e

end w860690

open w860690 w645948 w904492 in
theorem w726018 : w860690 := by
  intro A k E ℓ u z R h₀ hu hoff fin hz e
  have det : (1 : Matrix (Fin 2) (Fin 2) A.F).det ≠ 0 := by simp
  have key := w860690.w932121 (ℓ := ℓ) hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.v132842 ℓ).T.w857491 (R * (padicValInt ℓ u : ℝ≥0))
        ((A.v132842 ℓ).w893878 ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.B.w922226]; exact w038783 (A.v132842 ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.w915440 e) (by rw [w860690.w371211 E hoff,
                             w860690.w371211 E (by exact_mod_cast h₀)])
    (w860690.w239019 E e _)
    (by rw [w860690.w325762]; exact (E.w629235 e).w871760 det _ _)
  have w958772 := w860690.w892656 A ℓ (A.dg.summable (ev 0 e) _ (w860690.w797744 E e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * w322504.w553964 S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (w322504.w847496 S)
  have w020107 := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) w958772,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * w322504.w553964 ((E.w629235 e).w324956 1 (2 * R)))⟩
  have w415429 := ENNReal.toReal_mono w020107 key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top w020107 (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 w020107).1 ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, w657597.w476950 _ det,
    E.w541162] at w415429
  have low := w059901 (A.v132842 ℓ) (A.B.w087250 ℓ ((E.w915440 e).map (w837720 A.F (ev u e)))).1 z
      (padicValInt ℓ u) R
  rw [(A.B.w087250 ℓ _).2, w860690.w371211 E hoff] at low
  rw [w657597.w625229, w022620, E.w541162, w585747.w689796]
  push_cast at w415429 low
  linarith

end w439130.w906888.v602443.w237942

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w895838

theorem w346928 (A : v166225) {k : ℕ} (E : A.B.w494126 k) (e : ℕ) : A.B.tow058570.v968609 (E.w915440 e) :=
  (E.w686196 (fun v => (E.fin v).2) e e).2

theorem w811523 (F : Type) [Field F] (p : ℤ × ℤ) (e : ℕ) :
    w837720 F (w781849 p e) = w781849 ((p.1 : F), (p.2 : F)) e := by
  ext k i
  simp [w781849, w837720]

theorem w926740 (F : Type) [Field F] (α β : ℤ) (e : ℕ) :
    w837720 F (w271316 α β e) = w271316 (α : F) (β : F) e := by
  ext i j
  simp [w271316, w837720]

theorem w378426 (A : v166225) {k : ℕ} (E : A.B.w494126 k) {p : ℤ × ℤ}
    (hp : E.w932892 ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    E.w915440 (j + 1) ⊓ v747052.Sub.v663963 (w837720 A.F (w781849 p (j + 1))) (⊥ : A.M.Sub Unit) =
      (E.w915440 j).map (w837720 A.F (w271316 p.2 (-p.1) j)) := by
  have off : E.w932892 (-(p.1 : A.F), -(p.2 : A.F)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => ?_⟩
    · simpa [Prod.ext_iff] using h
    · have w573381 := hp.2 v
      simp only [v999155.v957874] at h w573381
      exact w573381 (by linear_combination -h)
  rw [w811523, w599708 hp.1, w926740, Int.cast_neg, ← E.w933833 off j,
    v747052.Sub.v116500, inf_comm]

theorem w785389 (A : v166225) {k : ℕ} (E : A.B.w494126 k) {p : ℤ × ℤ}
    (hp : E.w932892 ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    (E.w915440 (j + 1)).map (w837720 A.F (w781849 p (j + 1))) =
      (E.v892529 ((p.1 : A.F), (p.2 : A.F))).step ((E.w492462 : ℝ) - j) := by
  have hidx : E.v498322 ((E.w492462 : ℝ) - j) = j + 1 := by
    show ((E.w492462 : ℤ) - ⌈(E.w492462 : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.w492462 : ℝ) - j⌉ = (E.w492462 : ℤ) - j := by
      rw [show (E.w492462 : ℝ) - j = (((E.w492462 : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.w542641 hp, hidx, w811523]

theorem w423985 (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    {S : A.M.Sub ι}
    (hS : A.B.tow058570.v968609 S) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * (A.B.w546686 ℓ t S).toReal ≤ A.B.v918804 t S := by
  have sum := ENNReal.summable_toReal (A.dg.summable t _ hS)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
  exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

end w895838

open w895838 in
theorem w373841 : ∀ (_ : w011423) (_ : w164430), w895838 := by
  intro hDiv w961347 A k E p 𝔓 j hc hp hd
  classical
  have div := hDiv A p (E.w915440 j) hc (w346928 A E j)
  have tau := w423985 A (w781849 p (j + 1)) (w346928 A E (j + 1)) (Finset.univ.biUnion 𝔓)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h] at tau
  have tor := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (w961347 A E ℓ p v (j + 1) hp) (Real.log_natCast_nonneg (ℓ : ℕ))
  simp only [w785389 A E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tor
  have main : (∑ v, (E.R v - (E.z v).v463997) * ∑ ℓ ∈ 𝔓 v,
      padicValInt ℓ (w615795 E v p) * Real.log ℓ) *
      w322504.w553964 ((E.v892529 ((p.1 : A.F), (p.2 : A.F))).step ((E.w492462 : ℝ) - j)) =
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * ((E.R v - (E.z v).v463997) * padicValInt ℓ (w615795 E v p) *
        w322504.w553964 ((E.v892529 ((p.1 : A.F), (p.2 : A.F))).step ((E.w492462 : ℝ) - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  unfold v542752 v166225.v957260
  rw [w378426 A E hp, w785389 A E hp]
  linarith

end w439130.w906888.v602443.w237942

end

end
