module
public import P.M25131
public import P.M90104
public import P.M96062
public import P.M07097
public import P.M17947
public import P.M65838
public import P.M71103

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701

namespace w693467
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w987642 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (w904492.w781849 x e).map φ = w904492.w781849 (φ x.1, φ x.2) e := by
  ext i j
  simp [w904492.w781849, map_mul, map_pow]

theorem w386273 {K : Type} [CommRing K] {M : w322504.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) {A B : M.Sub ι} (hAB : A ≤ B) :
    w322504.w553964 (B.map t) - w322504.w553964 (A.map t) ≤ w322504.w553964 B - w322504.w553964 A := by
  have hA := w322504.w361357 t A
  have hB := w322504.w361357 t B
  have hK : w322504.w553964 (A ⊓ v747052.Sub.v663963 t ⊥) ≤ w322504.w553964 (B ⊓ v747052.Sub.v663963 t ⊥) :=
    w322504.w367611.monotone (inf_le_inf_right _ hAB)
  linarith

theorem w773459 {k : ℕ} (E : h.w555175 k) (p : v921748 L) (E' : w904492.v999155 (h.A.res p.1.P).M k)
    (hE : E.w540751 p E') (q : 𝓞 L × 𝓞 L) (hq : E'.w932892 (p.1.ι q.1, p.1.ι q.2)) :
    E.w932892 ((q.1 : L), (q.2 : L)) := by
  obtain ⟨h0, w573381⟩ := hq
  refine ⟨fun h' => h0 ?_, fun v w961853 => w573381 v ?_⟩
  · have h1 : (q.1 : L) = 0 := congrArg Prod.fst h'
    have h2 : (q.2 : L) = 0 := congrArg Prod.snd h'
    have w860464 : q.1 = 0 := by exact_mod_cast h1
    have h2' : q.2 = 0 := by exact_mod_cast h2
    simp [w860464, h2']
  · have hc : (((E.w858857 v 0 0 * q.1 + E.w858857 v 0 1 * q.2 : 𝓞 L)) : L) = 0 := by
      have := w961853
      simp only [w904492.v999155.v957874, E.cast v, toF, Matrix.map_apply] at this
      push_cast
      exact this
    have hz : E.w858857 v 0 0 * q.1 + E.w858857 v 0 1 * q.2 = 0 := by exact_mod_cast hc
    have := congrArg p.1.ι hz
    simp only [w904492.v999155.v957874, hE.1 v, Matrix.map_apply]
    simpa [map_add, map_mul] using this

theorem w178012 {k : ℕ} (E : h.w555175 k) (p : v921748 L) (E' : w904492.v999155 (h.A.res p.1.P).M k)
    (hE : E.w540751 p E') (q : 𝓞 L × 𝓞 L) (n : ℕ) :
    w919496.rel ((E'.w915440 n).map (w904492.w781849 (p.1.ι q.1, p.1.ι q.2) n))
        ((h.res p).red ((E.w915440 n).map (w904492.w781849 ((q.1 : L), (q.2 : L)) n))) ≤
      w322504.w553964 (E'.w915440 n) - w322504.w553964 (E.w915440 n) := by
  have w605702 : (h.res p).red (w982506.lam E.z E.R) = w982506.lam E'.z E.R := by
    simp only [w982506.lam, w507421.w445812]
    congr 1
    funext i
    rw [hE.2.1]
    simp only [v166225.w420401, w507421.w420401, w560912.w040377]
  have hΓ := w797651 (algebraMap (𝓞 L) L) E.tov999155 E.w858857 (fun v => E.cast v) E.one n
  have w994983 := w797651 p.1.ι E' E.w858857 hE.1 E.one n
  rw [hE.2.2] at w994983
  have w418967 : (h.res p).red (E.w915440 n) ≤ E'.w915440 n := by
    rw [hΓ, w994983, ← w605702]
    exact w507421.w675803 (h.res p) _ _
  have w000881 : toF (w904492.w781849 q n) = w904492.w781849 ((q.1 : L), (q.2 : L)) n := w987642 _ q n
  have w597734 : (w904492.w781849 q n).map p.1.ι = w904492.w781849 (p.1.ι q.1, p.1.ι q.2) n := w987642 _ q n
  have hJX : ((h.res p).red (E.w915440 n)).map (w904492.w781849 (p.1.ι q.1, p.1.ι q.2) n) ≤
      (h.res p).red ((E.w915440 n).map (w904492.w781849 ((q.1 : L), (q.2 : L)) n)) := by
    rw [← w000881, ← w597734]
    exact (h.res p).w738573 _ _
  have hJY : ((h.res p).red (E.w915440 n)).map (w904492.w781849 (p.1.ι q.1, p.1.ι q.2) n) ≤
      (E'.w915440 n).map (w904492.w781849 (p.1.ι q.1, p.1.ι q.2) n) := v747052.Sub.v146988 _ w418967
  have hlen := w386273 (w904492.w781849 (p.1.ι q.1, p.1.ι q.2) n) w418967
  rw [(h.res p).w884336] at hlen
  have hmono := w322504.w367611.monotone (le_inf hJY hJX)
  simp only [w919496.rel, w322504.w230914]
  linarith

theorem w426773 {k : ℕ} (E : h.w555175 k) (p : v921748 L) (E' : w904492.v999155 (h.A.res p.1.P).M k)
    (hE : E.w540751 p E') (q : 𝓞 L × 𝓞 L) (hq : E'.w932892 (p.1.ι q.1, p.1.ι q.2)) :
    dist (h.w420401 p (E.v892529 ((q.1 : L), (q.2 : L)))) (E'.v892529 (p.1.ι q.1, p.1.ι q.2)) ^ 2 ≤
      4 * E.w492462 * ∑ e ∈ Finset.Icc 1 (2 * E.w492462), (w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e)) := by
  have hoff := w773459 h E p E' hE q hq
  have w181890 : E'.w492462 = E.w492462 := by
    unfold w904492.v999155.w492462
    rw [hE.2.2]
  have hidx : ∀ a, E'.v498322 a = E.v498322 a := fun a => by
    unfold w904492.v999155.v498322
    rw [w181890]
  have hXs : ∀ a, (h.w420401 p (E.v892529 ((q.1 : L), (q.2 : L)))).step a =
      (h.res p).red ((E.w915440 (E.v498322 a)).map (w904492.w781849 ((q.1 : L), (q.2 : L)) (E.v498322 a))) := fun a => by
    simp only [v166225.w420401, w507421.w420401, w560912.w040377]
    rw [E.w542641 hoff a]
  have w502759 : ∀ a, (E'.v892529 (p.1.ι q.1, p.1.ι q.2)).step a =
      (E'.w915440 (E.v498322 a)).map (w904492.w781849 (p.1.ι q.1, p.1.ι q.2) (E.v498322 a)) := fun a => by
    rw [E'.w542641 hq a, hidx a]
  have w445303 : w560912.v804745 (E.v892529 ((q.1 : L), (q.2 : L))) E.w492462 := by
    rw [← E.w775319 hoff]
    exact w904492.w093234 (E.w093978 hoff.1)
  have hWY : w560912.v804745 (E'.v892529 (p.1.ι q.1, p.1.ι q.2)) E.w492462 := by
    rw [← w181890, ← E'.w775319 hq]
    exact w904492.w093234 (E'.w093978 hq.1)
  have w028004 : ∀ a, (h.w420401 p (E.v892529 ((q.1 : L), (q.2 : L)))).step a =
      (h.res p).red ((E.v892529 ((q.1 : L), (q.2 : L))).step a) := fun a => by
    simp only [v166225.w420401, w507421.w420401, w560912.w040377]
  have w894875 : w560912.v804745 (h.w420401 p (E.v892529 ((q.1 : L), (q.2 : L)))) E.w492462 := by
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [w028004, w445303.low a ha, w507421.w362072]
    · rw [w028004, w445303.high a ha, w507421.w350110]
  have w850081 : (E'.v892529 (p.1.ι q.1, p.1.ι q.2)).v463997 = (h.w420401 p (E.v892529 ((q.1 : L), (q.2 : L)))).v463997 := by
    rw [← E'.w775319 hq, E'.w818702 hq.1]
    simp only [v166225.w420401, w507421.w420401, w560912.w274516]
    rw [← E.w775319 hoff, E.w818702 hoff.1]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hE.2.1 v]
    simp only [v166225.w420401, w507421.w420401, w560912.w274516]
  set G : ℕ → ℝ := fun n => w919496.rel ((E'.w915440 n).map (w904492.w781849 (p.1.ι q.1, p.1.ι q.2) n))
    ((h.res p).red ((E.w915440 n).map (w904492.w781849 ((q.1 : L), (q.2 : L)) n))) with w281082
  have hG : ∀ a, w919496.rel ((E'.v892529 (p.1.ι q.1, p.1.ι q.2)).step a)
      ((h.w420401 p (E.v892529 ((q.1 : L), (q.2 : L)))).step a) = G (E.v498322 a) := fun a => by
    rw [hXs, w502759]
  have hint : ∫ a, w919496.rel ((E'.v892529 (p.1.ι q.1, p.1.ι q.2)).step a)
      ((h.w420401 p (E.v892529 ((q.1 : L), (q.2 : L)))).step a) =
      1 * ∑ i ∈ Finset.Ioc (-(E.w492462 : ℤ)) E.w492462, G (E.v498322 ((i : ℝ) * 1)) := by
    rw [w095602 one_pos (r := E.w492462)]
    · simp only [hG]
    · intro a
      rw [hG, hG]
      congr 1
      unfold w904492.v999155.v498322
      simp [Int.ceil_intCast]
    · intro a ha
      have ha' : a ≤ -(E.w492462 : ℝ) := by linarith
      rw [hWY.low a ha', w894875.low a ha']
      simp [w919496.rel]
    · intro a ha
      have ha' : a > (E.w492462 : ℝ) := by linarith
      rw [hWY.high a ha']
      simp [w919496.rel]
  have w441079 : ∀ i : ℤ, E.v498322 ((i : ℝ) * 1) = ((E.w492462 : ℤ) - i + 1).toNat := fun i => by
    unfold w904492.v999155.v498322
    simp [Int.ceil_intCast]
  have hsum : ∑ i ∈ Finset.Ioc (-(E.w492462 : ℤ)) E.w492462, G (E.v498322 ((i : ℝ) * 1)) ≤
      ∑ e ∈ Finset.Icc 1 (2 * E.w492462), (w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e)) := by
    calc ∑ i ∈ Finset.Ioc (-(E.w492462 : ℤ)) E.w492462, G (E.v498322 ((i : ℝ) * 1))
        ≤ ∑ i ∈ Finset.Ioc (-(E.w492462 : ℤ)) E.w492462, (w322504.w553964 (E'.w915440 ((E.w492462 : ℤ) - i + 1).toNat) -
            w322504.w553964 (E.w915440 ((E.w492462 : ℤ) - i + 1).toNat)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [w441079]
          exact w178012 h E p E' hE q _
      _ = ∑ e ∈ Finset.Icc 1 (2 * E.w492462), (w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e)) := by
          refine Finset.sum_nbij' (fun i => ((E.w492462 : ℤ) - i + 1).toNat) (fun e => (E.w492462 : ℤ) + 1 - e)
            ?_ ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_coe] at hi ⊢
            omega
          · intro e he
            simp only [Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_coe] at he ⊢
            omega
          · intro i hi
            simp only [Finset.mem_Ioc, Finset.mem_coe] at hi
            omega
          · intro e he
            simp only [Finset.mem_Icc, Finset.mem_coe] at he
            omega
          · intro i _
            rfl
  have w835017 : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
  rw [dist_comm]
  calc dist (E'.v892529 (p.1.ι q.1, p.1.ι q.2)) (h.w420401 p (E.v892529 ((q.1 : L), (q.2 : L)))) ^ 2
      ≤ 2 * E.w492462 * ∫ x, |x.1 - x.2| ∂w560912.w663959 (E'.v892529 (p.1.ι q.1, p.1.ι q.2))
          (h.w420401 p (E.v892529 ((q.1 : L), (q.2 : L)))) := (w560912.w542077 hWY w894875).1
    _ = 2 * E.w492462 * (2 * (1 * ∑ i ∈ Finset.Ioc (-(E.w492462 : ℤ)) E.w492462, G (E.v498322 ((i : ℝ) * 1)))) := by
      rw [w560912.w349975 w850081, hint]
    _ ≤ 2 * E.w492462 * (2 * (1 * ∑ e ∈ Finset.Icc 1 (2 * E.w492462), (w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e)))) := by
      gcongr
    _ = 4 * E.w492462 * ∑ e ∈ Finset.Icc 1 (2 * E.w492462), (w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e)) := by ring

end w693467

end w883580.Field
