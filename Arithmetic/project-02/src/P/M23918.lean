import P.M70741
import P.M40904

namespace w439130.w902588.v262029

open Module v581810
open scoped Classical NNReal

set_option linter.unusedVariables false

theorem v215511 : v947285 := w964287 w499360 (w239884 w499360) w981731

theorem w665400 : v608917 := w585940 w981731 v215511

theorem v930985 : w768047 := w402701 w981731 v215511 w665400 (w689527 w499360 w981731 w723207)

def w089145 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => S.w252693 → ∀ d (D₀ : Finset (w877358 Ω F))
  (ρ : S.w931005 → L), w980634 b d → Flat L b d → (∀ β ∈ S.v259673, ∃ c, w800083 M β c ∧ w623087 b (d c / c) (ρ β)) →
    ∃ (a : Derivation ℤ F F) (D : Finset (w877358 Ω F)) (N : ℕ) (σ : L), w076961 d a ∧ D.Nonempty ∧ Disjoint D₀ D ∧
      w071360 a D (w481399 M) N ∧ ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F), Submodule.span Ω (Set.range q) = X.R n 0 →
        w430315 b (w460837 X n b) q → ∃ τ, w116162 X n a D (w481399 M) N q τ ∧
          w623087 b (4 * τ) ((w108676 n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.v259673, ρ β)

def w892520 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ n ≥ (1 : ℤ), ∀ (r r' : ℕ) (e : Fin r → F)
  (e' : Fin r' → F), w041631 Ω e (C.X.R n 0) → w041631 Ω e' (C.X.R 2 0) → ∃ τ : Ω, ∀ (b : w267866 L t) (S : w753444 L)
    (M : w289150 Ω F S), w887255 C.X b.1 M → S.w252693 → ∃ ρ : ℚ, w673117 b τ ρ ∧
      (ρ : ℝ) = 13 * w553964 (w907786 Ω (C.ν n b) e) - w108676 n * w553964 (w907786 Ω (C.ν 2 b) e') +
        (13 * (n * (n - 1) / 2 : ℝ) - w108676 n) * M.v333875

theorem w379560 (cl : w325526) (ad : w900823) (w222759 : w792033) (w590779 : w738162) (rr : w527604) (w384715 : w294616) :
    w089145 := by
  have co := w265818 cl
  have la := w288643 cl
  have lo := w393820 cl co la
  have w072722 := w084581 cl ad w222759 w590779
  have rc := w961446 cl w222759 w590779 co w072722
  have w293067 := w808815 cl w222759 w590779 la w072722
  have w785338 := w146773 cl w222759 co lo w072722 rc w293067
  have w281353 := w019753 cl co la lo w072722 rc w785338 (w587720 ad) (w256364 cl w222759 w590779 rr co la lo w072722 rc)
  have w022064 := w536561 cl w590779 co lo w072722 rc w293067 w785338
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB d D₀ ρ hd hf hρ
  obtain ⟨-, uniq, alg, -, -, -, -, -, -, mk⟩ := w072722 L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, hdis⟩ := mk D₀
  obtain ⟨a, N, ha⟩ := w281353 L Ω F t ht hg X b S M hM d D hd hD
  obtain ⟨hp, -, hn⟩ := w785338 L Ω F t ht hg X b S M hM d a D N ha hf
  obtain ⟨σ, hσ⟩ := w077402 w499360 w981731 v215511 w665400 cl w222759 co la v930985
    (w632198 (w347395 cl co la lo)) (w896937 cl w222759) S hD hp
  obtain ⟨i⟩ := S.pos
  obtain ⟨x, hx, -⟩ := hD.2.2 i
  refine ⟨a, D, N, 2 * σ, ha.lift, ⟨x, hx⟩, hdis, ha.w045661, fun n hn2 r q hq hon => ?_⟩
  have ex : ∃ (e : w877358 Ω F → ℕ → F) (τ : Ω), (∀ x ∈ D, w704041 X n x (w481399 M x) (e x) ∧ ∀ j i, M.w393737 X n i (e x j) ≤ 1) ∧
      w638679 X n a D (w481399 M) N e q τ ∧ (∀ y ∈ S.w380327 n 0, ∃ q ∈ X.R n 0, w460837 X n b.1 q ≤ 1 ∧ M.w785338 X n q = y) ∧
      ((∀ x ∈ D, w682837 S n (M.sp x) (w840902 M) fun j => M.w785338 X n (e x j)) ∨ n = 1 ∧ ∀ x ∈ D, ∀ j β i,
        w366237 S 1 (w840902 M) β (w571971 i) (M.w785338 X n (e x (j + 1))) = if M.sp x = β ∧ j + 1 = i then 1 else 0) := by
    rcases hn2.eq_or_lt with rfl | h2
    · have io := w698045 cl w222759 w590779 co rc w384715 L Ω F t ht hg X b S M hM
      choose! e he using fun x hx => (io x (hD.2.1 x hx)).2
      obtain ⟨τ, hτ⟩ := w128918 X cl co la lo ha.lift ha.w045661 (fun x hx => (he x hx).1) hq
      exact ⟨e, τ, fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩, hτ, (io x (hD.2.1 x hx)).1,
        Or.inr ⟨rfl, fun x hx => (he x hx).2.2⟩⟩
    · choose! e he using fun x hx => w008288 cl w222759 w590779 rr co w072722 rc L Ω F t ht hg X b S M hM hB n h2 x (hD.2.1 x hx)
      obtain ⟨τ, hτ⟩ := (w001900 cl co lo Ω F X n).2 d a D _ N e r q ha.lift ha.w045661 (fun x hx => (he x hx).1) hq
      exact ⟨e, τ, fun x hx => ⟨fun j => ⟨((he x hx).1 j).1, Or.inr ((he x hx).1 j).2⟩, (he x hx).2.1⟩, hτ,
        w222759.w069986 L Ω F t ht hg X b S M hM hB n h2, Or.inl fun x hx => (he x hx).2.2⟩
  obtain ⟨e, τ, he, hτ, on, sp⟩ := ex
  obtain ⟨l, hl, hs⟩ := w022064 L Ω F t ht hg X b S M hM d a D N ha hf n hn2 e r q τ
    (fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩) hon he hτ
  have h2 := hσ n hn2 _ r _ l (w249309 w590779 w072722 L Ω F t ht hg X b S M hM n hn2 on r q hq hon) sp hs
  refine ⟨τ, ⟨e, fun x hx => (he x hx).1, hτ⟩, ?_⟩
  have h3 : ∑ β ∈ S.v259673, ρ β = 2 * ∑ β ∈ S.v259673, w919816 S (w947302 M a) (w840902 M) β := by
    have : ∑ β ∈ S.v259673, w919816 S (w947302 M a) (w840902 M) (S.w224517 β) = ∑ β ∈ S.v259673, w919816 S (w947302 M a) (w840902 M) β := by
      have mem : ∀ β ∈ S.v259673, S.w224517 β ∈ S.v259673 := fun β hβ => by
        simp only [w753444.v259673, Set.Finite.mem_toFinset, Set.mem_setOf_eq, S.w460929] at hβ ⊢
        exact hβ.symm
      exact Finset.sum_nbij' S.w224517 S.w224517 mem mem (fun β _ => S.w460929 β) (fun β _ => S.w460929 β) fun _ _ => rfl
    rw [two_mul]
    nth_rewrite 2 [← this]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    obtain ⟨c, hc, hc'⟩ := hρ β hβ
    exact uniq _ _ _ hc' (hn β hβ c hc)
  have h4 := (alg _ _ _ _ (alg _ _ _ _ hl hl).1 (alg _ _ _ _ hl hl).1).1
  convert h4 using 1
  · ring
  · rw [h3]
    linear_combination -2 * h2

theorem w466024 (cl : w325526) (ad : w900823) (w222759 : w792033) (bu : w277282) (w747348 : w863515)
    (lt : w089145) : w892520 := by
  have co := w265818 cl
  have la := w288643 cl
  have lo := w393820 cl co la
  have w654577 := w001900 cl co lo
  have cp := w253718 cl co la (w224933 cl co lo)
    (w357073 w499360 w981731 v215511 w665400 cl co la v930985 (w347395 cl co la lo))
  have w744003 := w126290 cl co w991725
  have al := w017162 cl (w075488 cl ad)
  intro L Ω F _ _ _ _ _ _ t ht hg C n hn r r' e e' he w681963
  have := ht.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  obtain ⟨d, w718289, hd⟩ := al L Ω t ht
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := (la Ω F C.X).1 d 0
  obtain ⟨D₀, N₀, hp₀⟩ := (lo Ω F C.X d a₀ ha₀).1
  have ex : ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (e : Fin r → F), w041631 Ω e (C.X.R n 0) →
      ∃ τ, w116162 C.X n a₀ D₀ (fun P => P.v901826) N₀ e τ := fun n hn r e he => by
    rcases hn.eq_or_lt with rfl | hn
    · choose p hp using fun P : w877358 Ω F => w725036 C.X cl co (P.w768506 cl.w477299)
      exact (w128918 C.X cl co la lo ha₀ hp₀ (fun P _ => hp P) he.2).imp fun τ hτ => ⟨p, fun P _ => hp P, hτ⟩
    choose p hp using fun P : w877358 Ω F => (w654577 Ω F C.X n).1 hg hn P _ (P.w768506 cl.w477299)
    obtain ⟨τ, hτ⟩ := (w654577 Ω F C.X n).2 d a₀ D₀ _ N₀ p r e ha₀ hp₀ (fun P _ => hp P) he.2
    exact ⟨τ, p, fun P _ j => ⟨(hp P j).1, Or.inr (hp P j).2⟩, hτ⟩
  obtain ⟨τ, hτ⟩ := ex n hn r e he
  obtain ⟨τ', hτ'⟩ := ex 2 one_le_two r' e' w681963
  refine ⟨13 * τ - w108676 n * τ', fun b S M hM hB => ?_⟩
  obtain ⟨u, w463900, w775088, hres⟩ := hd b
  have wd : ∀ β, ∃ ρ : ℚ, β ∈ S.v259673 → M.v725453 β = ρ ∧ ∃ c, w800083 M β c ∧ w623087 b.1 ((u • d) c / c) (ρ : L) := by
    intro β
    by_cases hβ : β ∈ S.v259673
    · obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 hβ
      obtain ⟨ρ, h1, h2⟩ := w775088 c c0
      refine ⟨ρ, fun _ => ⟨?_, c, hc, by simpa [w623087] using h2⟩⟩
      have h3 := (w222759.coord L Ω F t ht C.X b S M hM.pre (S.w224517 β)).2.2.1
      rw [← h1, ← hM.ext (S.w224517 β).1, ← hc, map_mul, h3, mul_one, w289150.v725453]
    · exact ⟨0, fun h => absurd h hβ⟩
  choose ρ hρ using wd
  obtain ⟨a, D, N, σ, ha, w713276, hdis, hp, hl⟩ := lt L Ω F t ht hg C.X b S M hM hB (u • d) D₀ (fun β => ρ β) w463900
    (fun c => by simp [w718289]) fun β hβ => (hρ β hβ).2
  obtain ⟨σ', hσ⟩ := cp Ω F C.X d u a₀ a D₀ D _ _ N₀ N ha₀ ha hp₀ hp hdis w713276
  have small : ∀ (m : ℚ) (x : Ω), b.1 x < 1 → b.1 (m * x) < 1 := fun m x hx => by
    have := b.v179990 (m : L)
    rw [map_ratCast] at this
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right this (by simp) hx
  have key : ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (e : Fin r → F) τ, w041631 Ω e (C.X.R n 0) →
      w116162 C.X n a₀ D₀ (fun P => P.v901826) N₀ e τ → ∃ κ : ℚ, w553964 (w907786 Ω (C.ν n b) e) = κ ∧
        b.1 (4 * (u * τ - κ) + w108676 n * (4 * σ' - algebraMap L Ω σ) - n * (n - 1) * (∑ β ∈ S.v259673, ρ β : ℚ)) < 1 := by
    intro n hn r e τ he hτ
    obtain ⟨q, g, hq, hon, hg0, rfl⟩ := w928606.change (hn.eq_or_lt.elim (fun h => h ▸ (w747348 L Ω F t ht hg C).1 b)
      fun h => (bu L Ω F t ht hg C n h).1.1 b : v885827 b.1 (C.ν n b) (C.X.R n 0)) he
    obtain ⟨τ₁, h1, h2⟩ := hl n hn r q hq hon
    have h3 := hσ n (by omega) r _ _ _ he hτ (w744003 Ω F C.X (u • d) a D _ N n r q g τ₁ ha (fun P hP => (hp.1 P hP).1)
      (fun i => hq ▸ Submodule.subset_span ⟨i, rfl⟩) hg0 h1)
    obtain ⟨κ, h4, h5⟩ := w775088 _ hg0
    refine ⟨κ, by rw [(ad.norm Ω F F b.1).w267048 _ _ _ _ hon, h4], ?_⟩
    convert b.1.map_add_lt h2 (small 4 _ h5) using 2
    simp only [Derivation.smul_apply, smul_eq_mul] at h3
    simp only [map_add, map_mul, map_sum, map_intCast, map_ratCast]
    push_cast
    linear_combination -4 * h3
  obtain ⟨κ, w456038, w475049⟩ := key n hn r e τ he hτ
  obtain ⟨κ', k1', w119288⟩ := key 2 one_le_two r' e' τ' w681963 hτ'
  refine ⟨13 * κ - w108676 n * κ' + (13 * (n * (n - 1) / 2) - w108676 n) * ((∑ β ∈ S.v259673, ρ β) / 2), hres _ _ ?_, ?_⟩
  · convert b.1.map_sub_lt (small (13 / 4) _ w475049) (small (w108676 n / 4) _ w119288) using 2
    have : w108676 2 = 13 := by decide
    rw [this]
    push_cast
    ring
  · rw [w456038, k1', w289150.v333875, Finset.sum_congr rfl fun β hβ => (hρ β hβ).1]
    push_cast
    ring

theorem w902589 (cl : w325526) (ad : w900823) (w222759 : w792033) (w590779 : w738162) (rr : w527604) (bu : w277282)
    (w942729 : w014104) (mu : w975497) (w384715 : w294616) (w747348 : w863515) : w845019 := by
  intro L Ω F _ _ _ _ _ _ t ht hg C
  have m := ad.mean L Ω t ht
  have dl := ad.degree L Ω t ht F F F
  obtain ⟨sd, del, w187845⟩ := mu L Ω F t ht hg C
  obtain ⟨a2, -, ⟨r', e', s2, w399631, -⟩, -⟩ := bu L Ω F t ht hg C 2 le_rfl
  obtain ⟨v2, d2, -⟩ := dl.basis (C.ν 2) r' e' (s2 ▸ a2) w399631
  have a1 := w747348 L Ω F t ht hg C
  have : Module.Finite Ω (Submodule.span Ω (C.X.R 1 0 : Set F)) := by
    rw [Submodule.span_eq]
    exact cl.w581873 _ _ _
  obtain ⟨e, -, s1, w674330⟩ := Submodule.exists_fun_fin_finrank_span_eq Ω (C.X.R 1 0 : Set F)
  replace s1 := s1.trans (Submodule.span_eq _)
  obtain ⟨v1, d1, -⟩ := dl.basis (C.ν 1) _ e (s1.symm ▸ a1) w674330
  obtain ⟨τ, hτ⟩ := w466024 cl ad w222759 bu w747348 (w379560 cl ad w222759 w590779 rr w384715) L Ω F t ht hg C 1 le_rfl _ r' e e'
    ⟨w674330, s1⟩ ⟨w399631, s2⟩
  choose S M hM hB _ using w942729 L Ω F t ht hg C
  choose φ h1 h2 using fun b => hτ b (S b) (M b) (hM b) (hB b)
  obtain ⟨-, w233073, w470490⟩ := w732289 cl ad L Ω t ht τ φ h1
  have e1 : (13 : ℝ) • (fun b => w553964 (w907786 Ω (C.ν 1 b) e)) =
      (fun b => (φ b : ℝ)) + ((fun b => w553964 (w907786 Ω (C.ν 2 b) e')) + fun b : w267866 L t => delta L C.X b.1) := by
    funext b
    simp [h2, del b _ _ (hM b) (hB b), w108676]
    ring
  have e2 := m.w327158.smul 13 _ v1
  rw [e1, m.w327158.add _ (_ + _) w233073 (m.map₂ (· + ·) _ _ (by simp) v2 sd), m.w327158.add _ _ v2 sd, w470490, ← d1, ← d2, s1,
    s2] at e2
  have w694113 : w180682 (C.ν 1) (C.X.R 1 0) = C.la := by
    rw [v861911.la, v861911.v426578]
    linarith
  refine ⟨a1, w694113, fun n hn => ?_⟩
  rcases hn.eq_or_lt with rfl | hn
  · simp
  · rw [w187845 n hn, w694113, v861911.w488808]
    ring

end w439130.w902588.v262029
