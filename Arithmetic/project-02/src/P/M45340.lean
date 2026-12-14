module
public import P.M47607
public import P.M65290
public import P.M87037
public import P.M80367

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace w436414
variable {T : w424533 ρ} {t : ℕ} {E : w436414 T t}

theorem v601116.w231397 (hF : w732178) (hρ : v178736 ρ) (hT : ∀ j, T.w449565 j) (D : E.v601116) :
    E.w998114 := by
  classical
  obtain ⟨n, ρ', w694965, hV, hC⟩ := D.w777818 hρ hT
  let G := D.group hT hV hC
  obtain ⟨o, e, h0⟩ := G.cover (0 : E.w300491 k)
  obtain ⟨-, M, cF, hhom, w062432, w248070⟩ := hF k (w364015 r t) (Fin n) ρ' G o e h0
  have hinv : ∀ a l, ∃ (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k),
      D.w670164 cF a l P κ := fun a l => D.w926447 hT hV hC h0 w248070 a l
  choose P κ w532583 using hinv
  choose D₀ w341762 using fun (a c : Fin (w364015 r t + 1)) (m : Fin (r + 1)) =>
    w923624 (k := k) c (fun m => v724479 r t (index r t c).1 m (index r t c).2.2)
      (P a (index r t c).2.1 m)
  let d := Finset.univ.sup fun p : Fin (w364015 r t + 1) × Fin (w364015 r t + 1) × Fin (r + 1) =>
    D₀ p.1 p.2.1 p.2.2
  have hd : ∀ a c m, D₀ a c m ≤ d := fun a c m =>
    Finset.le_sup (f := fun p : Fin (w364015 r t + 1) × Fin (w364015 r t + 1) × Fin (r + 1) =>
      D₀ p.1 p.2.1 p.2.2) (Finset.mem_univ (a, c, m))
  choose w391041 w606593 w878389 using fun a c m => w341762 a c m d (hd a c m)
  let w923813 : Fin (w364015 r t + 1) → Fin (w364015 r t + 1) → Fin (w364015 r t + 1) →
      MvPolynomial (Fin (w364015 r t + 1)) k := fun a c l =>
    if w131038 r t c then cF a c l * MvPolynomial.X c ^ (d + 1)
    else w155584 c d (w391041 a c) (κ a (index r t c).2.1) l * MvPolynomial.X c ^ M
  have w721131 : ∀ c : Fin (w364015 r t + 1), v724479 r t (index r t c).1 (index r t c).2.1 (index r t c).2.2 = c :=
    fun c => (index r t).symm_apply_apply c
  have w003287 : ∀ l : Fin (r + 1), w131038 r t (v724479 r t l l none) := fun l => by
    simp [w131038]
  have hint : ∀ {L : Type} [Field L] [Algebra k L] {x : Fin (w364015 r t + 1) → L},
      w728480 (w095827 r t) x → ∃ b₀, x (v724479 r t b₀ b₀ none) ≠ 0 := by
    rintro L _ _ x ⟨c, hc, hx⟩
    obtain ⟨b₀, rfl⟩ := (w923254 c).1 ((w331449 c).1 hc)
    exact ⟨b₀, hx⟩
  have w713276 : ∀ {L : Type} [Field L] [Algebra k L] {x : Fin (w364015 r t + 1) → L}, (∀ i, aeval x (ρ' i) = 0) →
      w728480 (w095827 r t) x → ∀ {c}, x c ≠ 0 → ∀ ε, x (v724479 r t (index r t c).2.1 (index r t c).2.1 ε) ≠ 0 := by
    intro L _ _ x hx hI c hc ε
    obtain ⟨b₀, hb₀⟩ := hint hI
    exact D.w181787 hT w694965 hC hx hb₀ hc ε
  have hvc : ∀ {L : Type} [Field L] [Algebra k L] (a c : Fin (w364015 r t + 1))
      (x y : Fin (w364015 r t + 1) → L), w131038 r t c → x c ≠ 0 →
      w398704 (M + (d + 1)) (w923813 a c) (w095827 r t c) c x y = w398704 M (cF a c) ∅ c x y := by
    intro L _ _ a c x y hc hxc
    rw [(w331449 c).2 hc, ← w428873 (cF a c) (d + 1) hxc]
    congr 1
    funext l
    simp only [w923813, if_pos hc]
  have w013595 : ∀ {L : Type} [Field L] [Algebra k L] (a c : Fin (w364015 r t + 1))
      (x y : Fin (w364015 r t + 1) → L), ¬ w131038 r t c → x c ≠ 0 →
      w398704 (M + (d + 1)) (w923813 a c) (w095827 r t c) c x y =
        w398704 (d + 1) (w155584 c d (w391041 a c) (κ a (index r t c).2.1)) (w095827 r t c) c x y := by
    intro L _ _ a c x y hc hxc
    rw [← w428873 (w155584 c d (w391041 a c) (κ a (index r t c).2.1)) M hxc, add_comm M]
    congr 1
    funext l
    simp only [w923813, if_neg hc]
  have w107972 : ∀ {L : Type} [Field L] [Algebra k L] {x y : Fin (w364015 r t + 1) → L},
      w439130.w408040.v732650 ρ' x y → w728480 (w095827 r t) x → ∀ a c, x c ≠ 0 →
      w398704 (M + (d + 1)) (w923813 a c) (w095827 r t c) c x y =
        w398704 M (cF a (v724479 r t (index r t c).2.1 (index r t c).2.1 none)) ∅
          (v724479 r t (index r t c).2.1 (index r t c).2.1 none) x y := by
    intro L _ _ x y hxy hI a c hxc
    by_cases hc : w131038 r t c
    · have hcc : v724479 r t (index r t c).2.1 (index r t c).2.1 none = c := by
        obtain ⟨h1, h2⟩ := hc
        conv_rhs => rw [← w721131 c]
        rw [h1, h2]
      rw [hcc, hvc a c x y hc hxc]
    · have hx : ∀ i, aeval x (ρ' i) = 0 := fun i => (hxy.2 i).1
      have hc' : x (v724479 r t (index r t c).1 (index r t c).2.1 (index r t c).2.2) ≠ 0 := by rwa [w721131 c]
      rw [w013595 a c x y hc hxc, w469669 hc d (w391041 a c) _ y hxc (w713276 hx hI hxc none)
          (fun j => w713276 hx hI hxc _),
        w565226 D hT w694965 hC hhom w062432 (w532583 a (index r t c).2.1) hxy (w713276 hx hI hxc none) hc', w721131 c]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [w878389 a c m L x hxc]
      beta_reduce
      field_simp
      ring
  refine ⟨w364015 r t, n, ρ', G, fun R _ _ => AddEquiv.refl _, o, e,
    ⟨M + (d + 1), w364015 r t + 1, w923813, w095827 r t, ?_, ?_, ?_, ?_⟩, rfl, w694965, fun R S _ _ _ _ f P => rfl, h0,
    fun b => w331449 b, ?_⟩
  · intro a c l
    by_cases hc : w131038 r t c
    · simp only [w923813, if_pos hc]
      exact (hhom a c l).mul (isHomogeneous_X_pow c (d + 1))
    · simp only [w923813, if_neg hc]
      rw [add_comm M]
      exact (w262853 c d (w606593 a c) _ l).mul (isHomogeneous_X_pow c M)
  · intro L _ _ x hx hI c hxc l hl
    rcases w993388 hl with rfl | ⟨j, rfl⟩
    · exact w713276 hx hI hxc none
    · exact w713276 hx hI hxc _
  · intro L _ _ x hx hI a c hxc
    by_cases hc : w131038 r t c
    · rw [hvc a c x x hc hxc]
      have h1 : ∑ l, aeval x (cF a c l) * x l = 0 := by simpa using congrArg (aeval x) (w062432 a c)
      simp [w398704, h1]
    · rw [w013595 a c x x hc hxc, w469669 hc d (w391041 a c) _ x hxc (w713276 hx hI hxc none)
        (fun j => w713276 hx hI hxc _)]
      rw [Finset.sum_eq_zero (fun m _ => by rw [show ∀ u v : L, u * v - v * u = 0 from fun u v => by ring,
          zero_div, mul_zero]),
        Finset.sum_eq_zero (fun j _ => by rw [div_self (w713276 hx hI hxc _), div_self (w713276 hx hI hxc none), sub_self,
          mul_zero]), add_zero]
  · intro L _ _ x y hxy hI a b b' hb hb'
    have hx : ∀ i, aeval x (ρ' i) = 0 := fun i => (hxy.2 i).1
    rw [w107972 hxy hI a b hb, w107972 hxy hI a b' hb',
      ← w277221.w270494 (hhom a _) (w062432 a _) (w713276 hx hI hb none),
      ← w277221.w270494 (hhom a _) (w062432 a _) (w713276 hx hI hb' none)]
    exact w424533.w348601 G w694965 w248070 hxy (w713276 hx hI hb none) (w713276 hx hI hb' none) (w003287 _) (w003287 _) a
  · intro R _ _ b x y P Q hP hQ
    show G.w588642 (P - Q) o fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) +
      TrivSqZeroExt.inr (∑ l, aeval x (w923813 a b l) * y l)
    by_cases hb : w131038 r t b
    · have hxb : x b = 1 := by simpa using congrArg TrivSqZeroExt.fst (G.w400288 hQ).1
      have w990265 : (fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) +
          TrivSqZeroExt.inr (∑ l, aeval x (w923813 a b l) * y l) : Fin (w364015 r t + 1) → DualNumber R) =
          fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) + TrivSqZeroExt.inr (∑ l, aeval x (cF a b l) * y l) :=
        funext fun a => by simp only [w923813, if_pos hb, map_mul, map_pow, aeval_X, hxb, one_pow, mul_one]
      rw [w990265]
      exact w248070 R b x y P Q hP hQ
    · by_cases hR : Subsingleton R
      · have : Subsingleton (DualNumber R) :=
          ⟨fun u v => TrivSqZeroExt.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
        have h := w248070 R b x y P Q hP hQ
        convert h using 1
      · rw [not_subsingleton_iff_nontrivial] at hR
        have : Nontrivial (DualNumber R) :=
          ⟨⟨0, 1, fun h => zero_ne_one (α := R) (by simpa using congrArg TrivSqZeroExt.fst h)⟩⟩
        exact absurd (G.w400542 hQ) hb

end w436414
end w387988.w430892
