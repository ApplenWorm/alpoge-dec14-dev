import P.M98742

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

theorem v769418 (k : w032377) (it : w527474) (h1 : v232698) (h2 : v251379) (h3 : v419420) (h4 : w854257) (h5 : w987889)
    (w911673 : w766327) (h7 : w882203) (w376869 : w662055) (w004267 : w710469) (w754179 : v651840) (w206190 : w618290) (h12 : w562726) (h13 : w545467)
    (w428469 : w743105) (w147580 : w403728) (w306891 : w181940) : w101886 := by
  intro L Ω F _ _ _ _ _ _ t hB hg C r ξ d₀ a hd hL ha hk φ hφ hc
  obtain ⟨ρ, E, η, hX, hE, hκ⟩ := h1 L Ω F t hB hg C r ξ d₀ a hd hL ha hk
  obtain ⟨hK, hn, A, A', hA, hA'⟩ := h2 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨B, hI⟩ := it L Ω (AlgebraicClosure F) t _ hB hK
  have w544947 := k.w246212.mean L Ω t hB
  have hχ : (0 : ℝ) < 2 * w236986 Ω F - 2 := by
    have : (2 : ℝ) ≤ w236986 Ω F := by exact_mod_cast hg
    linarith
  set χ : ℝ := 2 * w236986 Ω F - 2 with w376265
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, n, hy, w746062, hex⟩ := h3 L Ω F t hB hg ρ r E η ξ hE φ (ε / 2) hφ (hX ▸ hc) (by positivity)
  obtain ⟨d, hG⟩ := h4 L Ω F t hB hg ρ r E η ξ hE y n hy hex
  obtain ⟨N, -⟩ := hy.1
  obtain ⟨hN, π₀, hπ₀, -⟩ := w544947.w683356 N
  obtain ⟨b₀, -⟩ := hπ₀ (@Nonempty.some _ (@Infinite.nonempty _ (k.w482450.w807625 L N.1)))
  have hadm := (hG b₀).1.adm
  obtain ⟨ν, hν, hball⟩ := h5 L Ω t hB F ρ d hadm.base.1 hadm.base.2
  have w463900 := w911673 L Ω t hB ρ ν hν E.κ fun b => by
    obtain ⟨c, hc⟩ := (hG b).1.w422886
    exact ⟨c, fun v w573381 => hc v ((hball b v).1 w573381)⟩
  obtain ⟨-, hls, hl⟩ := h7 L Ω t hB ρ ν hν r E.Ξ
  obtain ⟨n', π, κ', ν', hν', hle, hκ', w406896, hst, w795580⟩ :=
    w376869 L Ω t hB ρ ν hν r E.Ξ E.κ (ε / 2 / χ) hκ w463900 (by positivity)
  have s1 : v114827 ((1 / 3 : ℝ) • y) := w544947.map₂ (fun u _ => (1 / 3 : ℝ) * u) y y (by simp) hy hy
  have s2 : v114827 ((-χ / 3) • w630835 ν E.Ξ) := w544947.map₂ (fun u _ => (-χ / 3) * u) _ _ (by simp) hls hls
  have hz : v114827 ((1 / 3 : ℝ) • y + (-χ / 3) • w630835 ν E.Ξ) := w544947.map₂ (fun u v => u + v) _ _ (by simp) s1 s2
  have hm : v463997 ((1 / 3 : ℝ) • y + (-χ / 3) • w630835 ν E.Ξ) = 1 / 3 * v463997 y + -χ / 3 * v463997 (w630835 ν E.Ξ) := by
    rw [w544947.w327158.add _ _ s1 s2, w544947.w327158.smul _ _ hy, w544947.w327158.smul _ _ hls]
  obtain ⟨m1, w066881, w894543⟩ := w004267 L Ω F t hB hg ρ r E η ξ hE y _ n d hz hG fun b z' ⟨m, m', p1, p2, w042049, w182631⟩ => by
    have := hl b m m' (fun v w573381 => p1 v ((hball b v).1 w573381)) (fun j => ⟨(hball b _).2 (p2 j).1, (p2 j).2⟩) w042049
    have := mul_le_mul_of_nonneg_left this hχ.le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨w362547, G, hS⟩ := w754179 L Ω F t hB hg ρ r E η ξ hE _ hK B hI A A' n d ν hA' (fun b => (hG b).1) hν hball
  have hs : (algebraMap F (AlgebraicClosure F) ∘ fun i : d => i.1.s) ≠ 0 := fun h =>
    ((w306891 L Ω F t hB hg ρ r E η ξ hE).2 n d hadm).1.1 (funext fun i => by simpa using congrFun h i)
  obtain ⟨P', G', e, hS'⟩ := w206190 L Ω _ t _ hB hK A A' hA ρ (n' + 1) E.κ ν _ G d _ _ _ hs hS π κ' ν' hν' hle hκ' w406896
  have hN := h12 L Ω F t hB hg ρ r E η ξ hE _ hK B hI n d _ e hadm hz w362547 m1 w066881 w894543
  have e1 := h13 L Ω _ t _ hB hK A A' hA n' κ' ν' P' G' _ _ _ hS' B _ hI hN hst
  obtain ⟨-, -, e2⟩ := w428469 L Ω F t hB hg ρ r E η ξ hE _ hK B hI
  have w694113 := w147580 L Ω F t hB hg ρ r E η ξ hE _ hK B hI C hX.symm
  have hn' : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast hn
  have w033666 := mul_le_mul_of_nonneg_left e1 hn'.le
  rw [mul_add, mul_left_comm, e2, mul_left_comm, mul_div_cancel₀ _ hn'.ne', hm] at w033666
  have w574061 := mul_le_mul_of_nonneg_right w795580 hχ.le
  rw [add_mul, div_mul_cancel₀ _ hχ.ne'] at w574061
  linarith

theorem v524025
    (w158705 : w859002) (w663048 : w755815) (w021636 : w180496) (w865705 : w690350) (w351710 : w768000)
    (w401914 : w205275) (w686627 : w707204) (w240382 : w369144) (w442297 : w233117)
    (w784236 : w925876) (w985125 : w785793) (w209307 : w897440) (w384411 : w531949)
    (w523367 : w431506) (w195060 : w395961) (w043266 : w467659) (w605818 : w356976) (w818078 : w929955)
    (w882224 : w645892) (w000339 : w463332) (w918803 : w934357) (w002132 : w187602) (w113082 : w008567)
    (w853310 : w470850) (w633706 : w529741) (w024372 : w436139) (w126933 : w815939)
    (w469570 : w371878) (w573197 : w656858) (w241206 : w560640) (w679490 : w556550) (w492600 : w132177)
    (w594845 : w894571) (w396289 : w401250) (w494427 : w601893) (w345802 : w134663)
    (w667292 : w987383) (w759126 : w652982) (w379266 : w756211) (w008862 : w053037)
    (w932560 : w867477) (w409216 : w700207) (w264464 : w724279) (w165303 : w440289)
    (w634338 : w450631) (w333863 : w506305) (w770758 : w610016) (w871752 : w177684)
    (w514930 : w245073) (w756273 : w959243) (w585617 : w906917) (w088586 : w659582) (w046060 : w171228)
    (w214834 : w758971) (w241519 : w692673) (w983087 : w248943) (w960754 : w333951) (w338555 : w175015)
    (w262559 : w880216) (w488027 : w255694) (w344050 : w108995) (w744437 : w151653) (w310985 : w910892)
    (w812641 : w623913) (w170612 : w536652) :
    w032377 → w606030 → w440473.w420940 → w527474 → w324180 → w904736 → w101886 := by
  intro k w265582 w743629 it w302158 m768693
  have w609356 : w987889 := w158705 k
  have w459267 : w766327 := w663048 k
  have w933860 : w882203 := w021636 k
  have w472755 : w724239 := w865705 k w933860
  have w598672 : w998314 := w351710 k
  have w768473 : w241845 := w401914 k
  have w861042 : w637327 := w686627 k w265582 w768473
  have w485795 : w662055 := w240382 k w472755 w598672 w861042
  have w435703 : w459188 := w442297 k w265582
  have w394489 : w737261 := w784236
  have w549454 : w540232 := w985125 k w265582 w394489
  have w344083 : w813894 := w209307 k w265582 w394489
  have w250178 : w266270 := w384411
  have w172679 : w802385 := w523367
  have w489607 : w922525 := w195060 w743629 w250178 w172679
  have w525291 : w618290 := w043266 k w265582 w394489
  have w036793 : w615236 := w605818 k w265582 w394489 w489607
  have w373607 : w147634 := w818078 k w265582 w394489
  have w954972 : w239289 := w882224 k w265582 w394489
  have w300335 : w514921 := w000339 k w265582 w394489 w768473 w549454 w344083 w954972
  have w948543 : w545467 := w918803 k w265582 w394489 w302158 m768693 w768473 w435703 w036793 w373607 w300335
  have w377033 : v001272 := w002132 k w265582
  have w614951 : v722125 := w113082 k w265582 w377033
  have w445869 : w270327 := w853310 k w265582
  have w945663 : w693077 := w633706 k w265582
  have w250374 : w419139 := w024372 k w265582 w945663
  have w062012 : v819083 := w126933 k w265582
  have w606470 : w481257 := w469570 k w265582 w945663 w062012
  have w401426 : w761229 := w573197 k w265582
  have w938003 : w824666 := w241206 k w265582 w614951 w401426
  have w565886 : Span := w679490 k w265582 w401426
  have w184185 : v156845 := w492600 k w265582
  have w084735 : w336682 := w594845 k w265582
  have w076016 : w057440 := w396289 k w265582 w377033 w565886 w184185 w084735
  have w193614 : w999830 := w494427 k w265582 w445869
  have w164443 : w235537 := w345802 k w265582 w445869
  have w656105 : w263109 := w667292 k w265582
  have w919183 : w120454 := w759126 k
  have w419434 : w454657 := w379266 k w265582
  have w493648 : w337177 := w008862 k w265582 w445869 w419434
  have w669581 : w852008 := w932560 k
  have w314504 : v818345 := w409216 k
  have w467294 : v232698 := w264464 k w265582
  have w157532 : v251379 := w165303 k
  have w665311 : w789697 := w634338 k
  have w277239 : w747720 := w333863 k
  have w649742 : w975222 := w770758 k
  have w694148 : v858877 := w871752 k
  have w545079 : w816080 := w514930 k
  have w304842 : w198344 := w046060 k
  have w703706 : w982565 := w214834 k w265582
  have w997899 : w113691 := w960754
  have w114929 : w181940 := w338555 k
  have w541590 : w551207 := w488027 k w265582 w114929
  have w148061 : w872811 := w344050 k w997899 w114929 w541590
  have w704477 : w743105 := w744437 k w265582 w114929
  have w016395 : w403728 := w310985 k w265582 w445869 w703706 w114929 w704477
  have w163509 : w562726 := w170612 k w157532 w114929 w148061 w704477 w016395
  have w415707 : w184612 := w995867 w250374 w606470 w938003 w076016 w193614 w164443
    w656105 w919183 w493648 w669581 w314504
  have w938645 : v992012 := w756273 k w265582 w114929
  have w864090 : w379938 := w585617 k w265582 w114929
  have w783011 : w712604 := w088586 k w265582 w114929 w864090
  have w159614 : v419420 := w241519 k w377033 w415707 w665311 w277239 w649742 w703706
  have w610269 : w854257 := w983087 k w665311 w277239 w649742 w694148 w545079 w938645 w864090 w783011 w304842
  have w864186 : w710469 := w262559 k w665311 w649742 w864090 w997899 w114929
  have w112491 : v651840 := w812641 k w265582 w394489 w114929 w864090
  exact v769418 k it w467294 w157532 w159614 w610269 w609356 w459267 w933860 w485795 w864186 w112491 w525291 w163509
    w948543 w704477 w016395 w114929

end w439130.w893729.v024315
