module
public import P.M17703
public import P.M21592
public import P.M48607
public import P.M22872

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655

namespace w822190
variable {G : ℕ → ℕ}

abbrev w513144 {K : Type} [Field K] [CharZero K] {τ : Type} [Fintype τ] (y : τ → K)
    (h : AlgebraicIndependent ℚ y) : w198150 := ⟨K, τ, y, h⟩

theorem w032604 (hT : v483322 G) (hG : w767388 G) {S : w192698} {g : ℕ} {θ : S.k} (hA : S.v214945 g θ)
    {p q : S.G.v294081 S.E} {x y : Fin (S.r + 1) → S.E} {b b' : Fin (S.r + 1)} (hp : p.v753664 x) (hq : q.v753664 y)
    (hxb : x b ≠ 0) (hyb : y b' ≠ 0) {d₀ : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hd₀ : d₀ ∈ w601558 S) (ha : aeval (Sum.elim x y) d₀ ≠ 0) :
    ∃ P : MvPolynomial (w274393 S (w601558 S)) ℤ, (((2 ^ G (G (G^[8] g))).factorial : ℕ) : S.E) =
      aeval (Sum.elim x y) d₀ * aeval (w083519 S θ (w601558 S) x y b b' (aeval (Sum.elim x y) d₀)) P := by
  classical
  obtain ⟨hS, hΛ, K₀, _, _, _, _, Z, w737203, ζ, T₀, w512847, hloc⟩ := hA
  obtain ⟨_, hD, hL⟩ := hS
  obtain ⟨hθ, ⟨μ, hμ0, w611074, w661051⟩, -, hr, -, -, -, -⟩ := hD
  obtain ⟨K₂, _, _, _, _, i, i', s, s', hind, hgen⟩ := w524964 S hloc w512847.2.1 w512847.2.2.1
  have w543378 := (w651656.w104839 S hloc S.E p).v915263 w512847.2.1 hp hxb
  have w067801 := (w651656.w104839 S hloc S.E q).v915263 w512847.2.1 hq hyb
  obtain ⟨w992962, w046161, hspec⟩ := hgen b b' w543378 w067801
  have w217862 := hspec p q x y hp hq hxb hyb
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : CharZero K₂ := charZero_of_injective_algebraMap (algebraMap S.E K₂).injective
  set X₀ : Fin (S.r + 1) → K₂ := fun l => s * (i (ζ l) / i (ζ b))
  set Y₀ : Fin (S.r + 1) → K₂ := fun l => s' * (i' (ζ l) / i' (ζ b'))
  have ha₀ : aeval (Sum.elim X₀ Y₀) d₀ ≠ 0 := fun h0 => ha (by
    have := w217862 (MvPolynomial.map (algebraMap S.k S.E) d₀) (by rw [aeval_map_algebraMap]; exact h0)
    rwa [aeval_map_algebraMap] at this)
  have w182689 : X₀ b ≠ 0 := by
    simp only [X₀, div_self ((map_ne_zero i).2 w543378), mul_one]
    exact hind.ne_zero (Sum.inl (Sum.inr ()))
  have w970761 : Y₀ b' ≠ 0 := by
    simp only [Y₀, div_self ((map_ne_zero i').2 w067801), mul_one]
    exact hind.ne_zero (Sum.inr (Sum.inr ()))
  have hmem := v063517 S hθ (w551816 S) w992962 w046161 (hΛ b) (hΛ b') w182689 w970761 ha₀
  set w491099 : (T₀ ⊕ Unit) ⊕ (T₀ ⊕ Unit) → K₂ :=
    Sum.elim (Sum.elim (fun t : T₀ => i (ζ t)) fun _ => s) (Sum.elim (fun t : T₀ => i' (ζ t)) fun _ => s')
  let w725258 := w513144 w491099 (hind.restrictScalars (algebraMap ℚ S.E).injective)
  have hA := hT.1.w496484
  have h4 : ∀ c, 4 ≤ G c := fun c => by have := w310582 hG c; omega
  have w839725 : g ≤ G g := (w275913.w331226 hG g).le
  have hθs : w854558 g w725258.y (algebraMap S.k K₂ θ) := w319448 _ hμ0 w611074 w661051
  have w721131 : ∀ (f : K₀ →ₐ[S.E] K₂) (j : T₀ → (T₀ ⊕ Unit) ⊕ (T₀ ⊕ Unit)), Function.Injective j →
      (∀ t, w491099 (j t) = f (ζ t)) → ∀ (c : K₂), w854558 2 w725258.y c →
      ∀ o, ∀ l, w854558 (G^[4] g) w725258.y (c * (f (ζ l) / f (ζ o))) := by
    intro f j hj w403120 c hc o l
    have hz : ∀ m, w854558 g w725258.y (f (ζ m)) := fun m =>
      w803655 (f : K₀ →+* K₂) (w := fun t : T₀ => ζ t) j hj w403120 (w512847.2.2.2 m)
    have hinv := v074912.w353828.v308409 hA (hz o)
    have h1 := (hA w725258 (G g) _ _ ((hz l).mono w839725) hinv).2.1
    have h2 := (hA w725258 (G (G g)) _ _ (hc.mono ((h4 _).trans' (by omega))) h1).2.1
    rw [div_eq_mul_inv]
    refine h2.mono ?_
    exact v312080 hG g (i := 3) (j := 4) (by omega)
  have hXs : ∀ l, w854558 (G^[4] g) w725258.y (X₀ l) :=
    w721131 i (fun t => Sum.inl (Sum.inl t)) (fun _ _ h => by simpa using h) (fun _ => rfl) s
      (w161162 w491099 (Sum.inl (Sum.inr ()))) b
  have w502759 : ∀ l, w854558 (G^[4] g) w725258.y (Y₀ l) :=
    w721131 i' (fun t => Sum.inr (Sum.inl t)) (fun _ _ h => by simpa using h) (fun _ => rfl) s'
      (w161162 w491099 (Sum.inr (Sum.inr ()))) b'
  have hT₀ : T₀.card ≤ S.r + 1 := (Finset.card_le_univ T₀).trans (by simp)
  have hτ : Fintype.card w725258.τ ≤ G g := by
    have := w310582 hG g
    simp only [w725258, w513144, Fintype.card_sum, Fintype.card_coe, Fintype.card_unit]
    omega
  obtain ⟨w977455, w654892⟩ := w783194 hT.1 hG S hL hr w725258 hτ hθs hXs w502759 b b' hd₀
  have w744702 : G g ≤ G (G^[8] g) := hG.1 ((w275913.w877084 hG g 8).trans' (by omega))
  obtain ⟨P, hP⟩ := w131308 hT.1 w977455 (fun l => (w161162 w491099 l).mono ((h4 _).trans' (by omega)))
    (hτ.trans w744702) w654892 ha₀ hmem
  exact ⟨P, w725503 S θ (w601558 S) b b' d₀ w217862 (mul_ne_zero (mul_ne_zero hxb hyb) ha) _ P hP⟩

theorem w292906 {σ k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) {θ : k}
    (hθ : algebraMap k E θ ∈ O) (q : MvPolynomial (Option σ) ℤ) (α : σ →₀ ℕ) :
    algebraMap k E ((aeval (fun o : Option σ => o.elim (C θ) X) q).coeff α) ∈ O := by
  classical
  induction q using MvPolynomial.induction_on generalizing α with
  | C a =>
    rw [aeval_C, MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · simp [intCast_mem]
    · rw [map_zero]; exact O.zero_mem
  | add p q hp hq => simpa [map_add] using add_mem (hp α) (hq α)
  | mul_X p o hp =>
    rcases o with _ | s
    · rw [map_mul, aeval_X, Option.elim_none, mul_comm, coeff_C_mul, map_mul]
      exact mul_mem hθ (hp α)
    · rw [map_mul, aeval_X, Option.elim_some, coeff_mul_X']
      split_ifs
      · exact hp _
      · rw [map_zero]; exact O.zero_mem

theorem w212412 {S : w192698} (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E) (p : S.G.v294081 S.E) :
    ∃ x, p.v753664 x ∧ S.v661921 O x := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (p.1.rep l)) Finset.univ_nonempty
  have w713276 : p.1.rep m ≠ 0 := by
    intro h0
    apply (w473788.v294081.w627354 p).v915263
    funext l
    have := hm l (Finset.mem_univ l)
    rw [h0, map_zero] at this
    exact (map_eq_zero O.valuation).1 (le_antisymm this zero_le)
  refine ⟨(p.1.rep m)⁻¹ • p.1.rep, (w473788.v294081.w627354 p).smul (inv_ne_zero w713276), fun l => ?_, m, hΛ m, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀, mul_comm]
    have h1 : O.valuation (p.1.rep m) ≠ 0 := (map_ne_zero _).2 w713276
    calc O.valuation (p.1.rep l) * (O.valuation (p.1.rep m))⁻¹
        ≤ O.valuation (p.1.rep m) * (O.valuation (p.1.rep m))⁻¹ := mul_le_mul_left (hm l (Finset.mem_univ l)) _
      _ = 1 := mul_inv_cancel₀ h1
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ w713276, map_one]

end w822190

open w822190 in
theorem w087871 : w822190 := by
  intro G G' w513829 hT S g θ hA
  classical
  have hG := w513829.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have w671926 := hA
  obtain ⟨⟨_, hD, hL⟩, hΛ, -⟩ := w671926
  obtain ⟨-, ⟨μ, hμ0, w611074, w661051⟩, -⟩ := hD
  set R := (2 ^ G (G (G^[8] g))).factorial
  have w221876 : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have w551013 : R ≤ G^[12] g := by
    calc R ≤ G (2 ^ G (G (G^[8] g))) := w275913.v435866 hG _
      _ ≤ G (G (G (G (G^[8] g)))) := hG.1 (w275913.w089393 hG _)
      _ = G^[12] g := by simp only [v340293 (G := G)]
  have h12 : G^[12] g + 2 ≤ G' g := by
    have key : G^[2] (G^[12] g) ≤ G' g := by
      rw [← Function.iterate_add_apply]
      exact w275913.w967015 w513829 g (by norm_num)
    change G (G (G^[12] g)) ≤ G' g at key
    have a1 := w275913.w331226 hG (G^[12] g)
    have a2 := w275913.w331226 hG (G (G^[12] g))
    omega
  have w799595 : g ≤ G' g := (w275913.w877084 hG g 12).trans' (by omega) |>.trans (by omega)
  refine ⟨{algebraMap S.k S.E θ, (R : S.E)⁻¹}, ⟨(Finset.card_le_two).trans (by omega), fun t ht => ?_⟩,
    fun O hO => ?_⟩
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · exact ⟨μ, hμ0, w611074.mono w799595, (w306758 (algebraMap S.k S.E) (fun _ => θ) μ).symm.trans
        (by rw [w661051, map_zero])⟩
    · rw [Finset.mem_singleton.1 ht]
      refine ⟨C (R : ℤ) * X () - 1, fun h0 => ?_, ?_, ?_⟩
      · have := congrArg (MvPolynomial.eval fun _ : Unit => (0 : ℤ)) h0
        simp at this
      · have h1 : v992012 (G^[12] g) (C (R : ℤ) : MvPolynomial Unit ℤ) := w191211 _ (by
          have := Nat.lt_two_pow_self (n := G^[12] g)
          simp only [Int.natAbs_natCast]
          omega)
        exact (((h1.mul (w721313 ())).v121055 (w002415 _))).mono (by omega)
      · simp [w221876]
  have w736379 : algebraMap S.k S.E θ ∈ O := hO _ (Finset.mem_insert_self _ _)
  have w298347 : (R : S.E)⁻¹ ∈ O := hO _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have w666257 : O.valuation (R : S.E) = 1 := by
    have h1 := (O.valuation_le_one_iff _).2 w298347
    have h2 : O.valuation (R : S.E) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O R)
    have h3 := congrArg O.valuation (mul_inv_cancel₀ w221876)
    rw [map_mul, map_one] at h3
    refine le_antisymm h2 ?_
    by_contra h4
    exact absurd h3 (ne_of_lt ((mul_le_of_le_one_right' h1).trans_lt (not_le.1 h4)))
  have hcoeff : ∀ j l, ∀ t ∈ (S.G.law j l).coeffs, algebraMap S.k S.E t ∈ O := by
    intro j l t ht
    obtain ⟨α, -, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 ht
    obtain ⟨q, -, e⟩ := hL j l
    rw [← e]
    exact w292906 O w736379 q α
  have w137697 : ∀ (p q : S.G.v294081 S.E) x y, p.v753664 x → q.v753664 y → S.v661921 O x → S.v661921 O y →
      ∃ j, S.v661921 O fun l => aeval (Sum.elim x y) (S.G.law j l) := by
    intro p q x y hp hq hx hy
    obtain ⟨w538510, b, -, hxb⟩ := hx
    obtain ⟨w598112, b', -, hyb⟩ := hy
    have w866779 : ∀ s, Sum.elim x y s ∈ O := by rintro (s | s) <;> simp [w538510, w598112]
    have w055743 : x b ≠ 0 := fun h => by simp [h] at hxb
    have w021028 : y b' ≠ 0 := fun h => by simp [h] at hyb
    obtain ⟨j₁, l₁, h₁⟩ := S.G.complete _ p q x y hp hq
    obtain ⟨⟨j, l⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin S.G.n × Fin (S.r + 1) => O.valuation (aeval (Sum.elim x y) (S.G.law p.1 p.2)))
      ⟨(j₁, l₁), Finset.mem_univ _⟩
    set a := aeval (Sum.elim x y) (S.G.law j l)
    have ha : a ≠ 0 := by
      intro h0
      have w918091 : O.valuation a = 0 := by rw [h0, map_zero]
      have := hmax (j₁, l₁) (Finset.mem_univ _)
      rw [w918091] at this
      exact h₁ ((map_eq_zero O.valuation).1 (le_antisymm this zero_le))
    have w278159 : ∀ j' l', aeval (Sum.elim x y) (S.G.law j' l') ∈ O := fun j' l' =>
      w794795.w713358 O _ (hcoeff j' l') w866779
    obtain ⟨P, hP⟩ := w032604 hT hG hA hp hq w055743 w021028 (w551816 S j l) ha
    have w548326 : ∀ t : S.E, O.valuation t = 1 → t⁻¹ ∈ O := fun t ht =>
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, ht, inv_one])
    have hav : O.valuation a ≠ 0 := (map_ne_zero _).2 ha
    have w964395 : ∀ i, w083519 S θ (w601558 S) x y b b' a i ∈ O := by
      rintro (_ | _ | s | (_ | _) | d)
      · exact w278159 j l
      · exact w736379
      · exact w866779 s
      · exact w548326 _ hyb
      · exact w548326 _ hxb
      · obtain ⟨⟨j', l'⟩, -, hd⟩ := Finset.mem_image.1 d.2
        change aeval (Sum.elim x y) d.1 / a ∈ O
        rw [← hd, ← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 hav)]
        exact hmax (j', l') (Finset.mem_univ _)
    have w445687 : ∀ Q : MvPolynomial (w274393 S (w601558 S)) ℤ, aeval (w083519 S θ (w601558 S) x y b b' a) Q ∈ O := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c => simp [intCast_mem]
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (w964395 i)
    have h1 : O.valuation (aeval (w083519 S θ (w601558 S) x y b b' a) P) ≤ 1 := (O.valuation_le_one_iff _).2 (w445687 P)
    have h2 := congrArg O.valuation hP
    rw [map_mul, w666257] at h2
    have h3 : O.valuation a ≤ 1 := (O.valuation_le_one_iff _).2 (w278159 j l)
    have w573381 : O.valuation a = 1 := by
      refine le_antisymm h3 ?_
      by_contra h4
      exact absurd h2 (ne_of_lt ((mul_le_of_le_one_right' h1).trans_lt (not_le.1 h4))).symm
    exact ⟨j, fun l' => w278159 j l', l, hΛ l, w573381⟩
  refine ⟨fun j l α => ?_, ?_, w137697⟩
  · obtain ⟨q, -, e⟩ := hL j l
    rw [← e]
    exact w292906 O w736379 q α
  · obtain ⟨x, hx, hxp⟩ := w212412 hΛ O 0
    obtain ⟨j, hj⟩ := w137697 0 0 x x hx hx hxp hxp
    have h0 := w353635.w938732 hx hx hj
    rw [sub_self] at h0
    exact ⟨_, h0, hj⟩

end w387988.w430892
