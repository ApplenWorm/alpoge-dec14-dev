module
public import P.M92149
public import P.M26876
import P.M56140
import P.M43385

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace w618655
open w439130.V.w618655

private theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (n := b + 2) (by omega) (b + 2))).trans (hG.2 b)

private theorem w759716 {G : ℕ → ℕ} (hG : w767388 G) (k b : ℕ) : b ≤ G^[k] b :=
  Function.id_le_iterate_of_id_le (w424165 hG) k b

section Val
variable {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F)

private theorem w721750 [CharZero K] [CharZero F] :
    ∃ z' : w439130.V.v294081 K F, (∀ a ∈ z.A, a ∈ z'.A ∧ z'.val a = z.val a) ∧
      ∀ q : ℚ, (q : K) ∈ z'.A := by
  let A' : Subring K :=
    { carrier := {y | ∃ n : ℕ, n ≠ 0 ∧ (n : K) * y ∈ z.A}
      mul_mem' := by
        rintro a b ⟨n, hn, ha⟩ ⟨n', hn', hb⟩
        refine ⟨n * n', mul_ne_zero hn hn', ?_⟩
        convert z.A.mul_mem ha hb using 1
        push_cast
        ring
      one_mem' := ⟨1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro a b ⟨n, hn, ha⟩ ⟨n', hn', hb⟩
        refine ⟨n * n', mul_ne_zero hn hn', ?_⟩
        convert z.A.add_mem (z.A.mul_mem (natCast_mem z.A n') ha)
          (z.A.mul_mem (natCast_mem z.A n) hb) using 1
        push_cast
        ring
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro a ⟨n, hn, ha⟩
        exact ⟨n, hn, by simpa using z.A.neg_mem ha⟩ }
  have hcast : ∀ n : ℕ, n ≠ 0 → (n : F) ≠ 0 := fun n hn => Nat.cast_ne_zero.mpr hn
  have w721472 : ∀ (y : K) (n n' : ℕ), n ≠ 0 → n' ≠ 0 → (n : K) * y ∈ z.A → (n' : K) * y ∈ z.A →
      z.val ((n : K) * y) / n = z.val ((n' : K) * y) / n' := by
    intro y n n' hn hn' h h'
    have e1 := z.v939105 (natCast_mem z.A n') h
    have e2 := z.v939105 (natCast_mem z.A n) h'
    rw [z.v009364] at e1 e2
    have w315725 : (n' : K) * ((n : K) * y) = (n : K) * ((n' : K) * y) := by ring
    rw [w315725, e2] at e1
    rw [div_eq_div_iff (hcast n hn) (hcast n' hn')]
    linear_combination -e1
  let ψ : A' → F := fun y =>
    z.val ((Classical.choose y.2 : ℕ) * (y : K)) / (Classical.choose y.2 : ℕ)
  have hψ : ∀ (y : A') (n : ℕ), n ≠ 0 → (n : K) * y ∈ z.A → ψ y = z.val ((n : K) * y) / n :=
    fun y n hn h => w721472 _ _ _ (Classical.choose_spec y.2).1 hn (Classical.choose_spec y.2).2 h
  let φ' : A' →+* F :=
    { toFun := ψ
      map_one' := by
        rw [hψ 1 1 one_ne_zero (by simp)]
        simpa using z.v009364 1
      map_mul' := by
        rintro ⟨a, n, hn, ha⟩ ⟨b, n', hn', hb⟩
        have hab : ((n * n' : ℕ) : K) * (a * b) = ((n : K) * a) * ((n' : K) * b) := by
          push_cast; ring
        rw [hψ _ (n * n') (mul_ne_zero hn hn') (by
          simpa only [Subring.coe_mul, hab] using z.A.mul_mem ha hb), hψ ⟨a, n, hn, ha⟩ n hn ha,
          hψ ⟨b, n', hn', hb⟩ n' hn' hb]
        simp only [Subring.coe_mul]
        rw [hab, z.v939105 ha hb, Nat.cast_mul, mul_div_mul_comm]
      map_zero' := by
        rw [hψ 0 1 one_ne_zero (by simp)]
        simpa using z.v009364 0
      map_add' := by
        rintro ⟨a, n, hn, ha⟩ ⟨b, n', hn', hb⟩
        have hA : (n' : K) * ((n : K) * a) ∈ z.A := z.A.mul_mem (natCast_mem z.A n') ha
        have hB : (n : K) * ((n' : K) * b) ∈ z.A := z.A.mul_mem (natCast_mem z.A n) hb
        have hab : ((n * n' : ℕ) : K) * (a + b) =
            (n' : K) * ((n : K) * a) + (n : K) * ((n' : K) * b) := by
          push_cast; ring
        rw [hψ _ (n * n') (mul_ne_zero hn hn') (by
          simpa only [Subring.coe_add, hab] using z.A.add_mem hA hB), hψ ⟨a, n, hn, ha⟩ n hn ha,
          hψ ⟨b, n', hn', hb⟩ n' hn' hb]
        simp only [Subring.coe_add]
        rw [hab, z.v854966 hA hB, z.v939105 (natCast_mem z.A n') ha,
          z.v939105 (natCast_mem z.A n) hb, z.v009364, z.v009364, Nat.cast_mul]
        field_simp [hcast n hn, hcast n' hn'] }
  have hmem : ∀ a ∈ z.A, a ∈ A' := fun a ha => ⟨1, one_ne_zero, by simpa using ha⟩
  refine ⟨⟨A', φ'⟩, fun a ha => ⟨hmem a ha, ?_⟩, fun q => ⟨q.den, q.den_ne_zero, ?_⟩⟩
  · rw [w439130.V.v294081.w557432 ⟨A', φ'⟩ (hmem a ha)]
    change ψ ⟨a, hmem a ha⟩ = _
    rw [hψ _ 1 one_ne_zero (by simpa using ha)]
    simp
  · have hq : (q.den : K) * (q : K) = q.num := by
      rw [Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
    rw [hq]
    exact intCast_mem z.A q.num

end Val

variable {G w' : ℕ → ℕ} {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
  {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ}

omit [CharZero F] in
theorem w569693.v754373 (S : w569693 G w' T₀ ρ₀ x m₀) (hG : w767388 G) (j : ℕ)
    (hw' : G^[j + 3] S.m ≤ w' S.m)
    (hnorm : v074912.v047363 G) (w468319 : v074912.v961944 G) (hgen : Field.w955944)
    (hcard : Fintype.card ι ≤ m₀)
    (h : MvPolynomial ι ℤ) (hh : v992012 (G^[j + 1] S.m) h) (hx : aeval x h = 0) :
    aeval S.w h = 0 := by
  by_contra w713276
  have hm : S.m ≤ G^[j + 1] S.m := w759716 hG _ _
  have w159613 : ¬ w536890 (G (max (G^[j + 1] S.m) (G (G^[j + 1] S.m)))) fun t : S.T => x t := by
    intro hE
    apply S.w958032
    refine w536890.mono ?_ hE
    rw [max_eq_right (w424165 hG _)]
    simpa only [Function.iterate_succ_apply'] using hw'
  exact w382034 hnorm w468319 hgen S.etale
    (fun i hi => v992012.mono hm (S.bounded i hi)) (hcard.trans (S.w400744.trans hm)) S.w S.spec
    S.rel S.indep w159613 h hh w713276 hx

theorem w569693.v950857 (S : w569693 G w' T₀ ρ₀ x m₀) (hG : w767388 G) (j : ℕ)
    (hj : 1 ≤ j) (hw' : G^[j + 3] S.m ≤ w' S.m)
    (hnorm : v074912.v047363 G) (w468319 : v074912.v961944 G) (hgen : Field.w955944)
    (w290885 : Field.w659887 G) (hcard : Fintype.card ι ≤ m₀) (𝒢 : Finset S.K)
    (h𝒢 : Field.w133511 (G^[j] S.m) (fun t : S.T => S.w t) 𝒢) :
    ∃ φ : w439130.V.v294081 S.K F, (∀ f ∈ 𝒢, f ∈ φ.A) ∧ (∀ i, S.w i ∈ φ.A ∧ φ.val (S.w i) = x i) ∧
      ∀ q : ℚ, (q : S.K) ∈ φ.A := by
  let E : w198150 := { K := S.K, τ := {t // t ∈ S.T}, y := fun t => S.w t, indep := S.indep }
  have w462811 : G S.m ≤ G^[j] S.m := by
    simpa using Monotone.monotone_iterate_of_le_map hG.1 (w424165 hG S.m) hj
  have hι : Fintype.card ι ≤ G^[j] S.m := hcard.trans (S.w400744.trans (w759716 hG _ _))
  have w887369 : E.w889322 (G^[j] S.m) S.w :=
    ⟨(Fintype.card_subtype_le _).trans hι, hι, fun l => w854558.mono w462811 (S.size l)⟩
  obtain ⟨H, w954584, w169195, w167635⟩ := w290885 E (G^[j] S.m) ι S.w 𝒢 w887369 S.w306196 h𝒢
  have w790870 : v992012 (G^[j + 1] S.m) H := by rwa [Function.iterate_succ_apply']
  have w708344 : aeval x H ≠ 0 := fun hx =>
    w169195 (S.v754373 hG j hw' hnorm w468319 hgen hcard H w790870 hx)
  obtain ⟨z, w893298, hzw⟩ := w167635 F x S.spec w708344
  obtain ⟨z', hz', hq⟩ := w721750 z
  exact ⟨z', fun f hf => (hz' f (w893298 f hf)).1,
    fun i => ⟨(hz' _ (hzw i).1).1, (hz' _ (hzw i).1).2.trans (hzw i).2⟩, hq⟩

end w618655

end w387988.w607049
