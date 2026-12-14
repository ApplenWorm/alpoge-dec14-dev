import P.M18250
import P.M61570
import P.M22378
import P.M68125
import P.M60646
import P.M04365

noncomputable section
namespace w439130.D
open Polynomial w357961.w560388.w846893
open w357961.w080701 (w702044)

theorem w740167 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * w355979 a N * (a * N * (N - 1)) + 3 * v989661 a N + 2 + (w355979 a N * (a * N * (N - 1)) + v989661 a N) ≤ w117922 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  simp only [w355979, v989661, w117922, Nat.add_sub_cancel]
  have h1 : a * (M + 1) ^ 2 ≤ a ^ 2 * (M + 1) ^ 4 := by
    have : 1 ≤ a * (M + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc a * (M + 1) ^ 2 ≤ (a * (M + 1) ^ 2) * (a * (M + 1) ^ 2) := Nat.le_mul_of_pos_right _ this
      _ = a ^ 2 * (M + 1) ^ 4 := by ring
  have h2 : a * M ≤ a ^ 2 * (M + 1) ^ 4 := by
    calc a * M ≤ a * (M + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ _ := h1
  nlinarith [h1, h2]

theorem w044222 {K : Type} [CommRing K] (f : MvPolynomial (Fin 2) K) :
    w647319 K (w330585 K (MvPolynomial.rename ![(0 : Fin 3), 2] f)) =
      MvPolynomial.aeval ![MvPolynomial.X (w074208 0 0), MvPolynomial.X (w074208 2 0)] f := by
  have h : (w647319 K).comp ((w330585 K).comp (MvPolynomial.rename ![(0 : Fin 3), 2])) =
      MvPolynomial.aeval ![MvPolynomial.X (w074208 0 0), MvPolynomial.X (w074208 2 0)] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [w647319, w330585, w642895]
  exact DFunLike.congr_fun h f

theorem w347264 (hW : w403565) (hP : w208639) (hF : w980542)
    (hR : ∀ (K : Type) [Field K] (a N w : ℕ) (G H : (w387038 K)[X]), w042895 a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
      (v163401 G H).IsHomogeneous (N * w)) : w372900 := by
  intro h0 _ _ _ _ _ h5 w911673 h7 w376869 w004267 w754179 w830030 w206190 w736717 a N p _ hp G m0 ζ α β lam hG hD w254759 hΔ hx hm hrel
  have ha : 1 ≤ a := hD.a1
  have hN : 2 ≤ N := hD.N2
  have h12 : 12 * a * N ^ 2 < p := by
    refine lt_of_le_of_lt ?_ hp
    unfold w117922 v989661 w355979
    nlinarith [Nat.zero_le (a * N ^ 2 * (a * N)), Nat.zero_le (a * (N - 1)), Nat.zero_le (a ^ 2 * N ^ 4)]
  obtain ⟨hhom, w083233, w246726, w064738, w000881, w579418, w795580, w640775⟩ := hW p (w702044 p) a N G m0 ζ hG
  obtain ⟨C0, w819175, hc0, hc1, w385885⟩ := h7 p (w702044 p) a (a * N) (w925569 G) hhom
  have w922230 : Lift p (w702044 p) a N G C0 := ⟨hG, ⟨α, β, lam, hD⟩, w254759, w819175, hc1, w385885⟩
  obtain ⟨b, w776756⟩ := w376869 p (w702044 p) a N G C0 w922230
  have w594103 : (v163401 (G.map (MvPolynomial.map w933866)) (derivative (G.map (MvPolynomial.map w933866)))).IsHomogeneous
      (a * N * (N - 1)) := by
    have h := hR (w702044 p) a N (a * (N - 1)) _ _ hD.form (w366139 hD.form)
      (w919156 hD.form)
    rwa [show N * (a * (N - 1)) = a * N * (N - 1) by ring] at h
  have w547309 : MvPolynomial.eval (w267009 ζ) (w330585 (w702044 p) (w925569 (G.map (MvPolynomial.map w933866)))) = 0 := by
    have h := w579418 (hrel 0) 0 (by norm_num)
    unfold w289551 at h
    rwa [hc0, w083233] at h
  have w537358 := w579418 (hrel 0) 1 (by norm_num)
  have hx' : w267009 ζ (0, 0) ≠ 0 := hx
  have w870431 : MvPolynomial.eval ![w267009 ζ (0, 0), w267009 ζ (2, 0)]
      (v163401 (G.map (MvPolynomial.map w933866)) (derivative (G.map (MvPolynomial.map w933866)))) ≠ 0 := hΔ
  obtain ⟨w812317, w731111, w474007, w663607, w167635⟩ := w890324 p (w702044 p) a N G C0 b (w267009 ζ) w922230 hhom w776756 w594103
  obtain ⟨hat, w107109, hg⟩ := w167635 w547309 hx' w870431
  obtain ⟨q, qs, w020806, R, R', w188411, w898539, w713276⟩ := h5 (w702044 p) p a N _ b _ _ w776756 h12 _ _
    (MvPolynomial.eval (w267009 ζ) (v999912 p) / w267009 ζ (0, 0) ^ (2 * p)) hat w107109
  have w561511 : w943200 p a N 0 R R' :=
    ⟨(h0 (w702044 p) a).2.2.1 _ _ _ (by omega) w898539.1, (h0 (w702044 p) a).2.2.1 _ _ _ (by omega) w898539.2⟩
  obtain ⟨q', w939531, w558500, w780418, hq', w270102, w785429⟩ := w911673 (w702044 p) p a N _ b _ _ w776756 h12 q qs w020806 R R' w188411 w561511
  obtain ⟨w261472, w996371, w526729⟩ := w004267 p (w702044 p) a N G C0 b w922230 h12 w776756 q' w939531 w558500 R R' w780418 w898539 hq' w270102 w785429
  have w759951 := w526729 (w267009 ζ) w547309 w537358 hx' w870431 w713276
  have hg0 : w519127 p (w702044 p) (w330585 (w702044 p) (w925569 (G.map (MvPolynomial.map w933866)))) ≠ 0 := by
    intro h; apply hg; rw [h, map_zero]
  obtain ⟨P, A, w465394, w926895, w627885, w974956, w788995, hA, w076856, w400209⟩ := hP p (w702044 p) a N (a * N * (N - 1)) _ (w289551 p (w702044 p) G 1)
    (w276576 p a N q' w939531 w558500) _ w754179 w830030 w206190 ha (by omega) hg0 w812317 w731111 w474007 w663607 w261472 w594103 w996371
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w686147 := w795580 ha _ P w627885
  have w143865 : ((p * v989661 a N : ℕ) : ℝ) / p = v989661 a N := by
    push_cast; field_simp
  rw [w143865] at w686147
  have w473490 : ∀ (e : ℕ) (E : w101995 (w702044 p)), E.IsWeightedHomogeneous (w231367 a p) e →
      e ≤ p * (w355979 a N * (a * N * (N - 1)) + v989661 a N) →
      w647319 (w702044 p) E ∈ w271546 p w184290 (w702044 p) 1 ((w355979 a N * (a * N * (N - 1)) + v989661 a N : ℕ) : ℝ) := by
    intro e E hE he
    refine w333856 (w795580 ha e E hE).2 ?_
    rw [div_le_iff₀ hp0]
    have : (e : ℝ) ≤ ((p * (w355979 a N * (a * N * (N - 1)) + v989661 a N) : ℕ) : ℝ) := by exact_mod_cast he
    push_cast at this ⊢
    linarith
  have w501192 : w647319 (w702044 p) (w330585 (w702044 p) (w925569 (G.map (MvPolynomial.map w933866)))) =
      (w439441 p (w702044 p) G m0 0).coeff 0 := by
    rw [← w246726 0 (by norm_num)]
    unfold w289551
    rw [hc0, w083233]
  have heq := congrArg (w647319 (w702044 p)) w788995
  simp only [map_mul, map_pow, map_add] at heq
  rw [w044222, w501192, w246726 1 (by norm_num), pow_mul (w647319 (w702044 p) (MvPolynomial.X (0, 0))), ← w640775] at heq
  have w875704 := hF p (w702044 p) (w439441 p (w702044 p) G m0) (w933866 m0) _ (w647319 _ P) (w647319 _ A) (w647319 _ w465394) (w647319 _ w926895)
    (a * N * (N - 1)) (w355979 a N) (v989661 a N) (w355979 a N * (a * N * (N - 1)) + v989661 a N) (w117922 a N) w736717 hm w064738 w594103 w254759
    w686147.2 (w473490 _ A hA (Nat.sub_le _ _)) (w473490 _ w465394 w076856 (Nat.sub_le _ _)) (w473490 _ w926895 w400209 (Nat.sub_le _ _)) heq
    (by unfold w117922; omega) (w740167 ha hN)
  refine ⟨w647319 _ P, w333856 w686147.2 (by exact_mod_cast (by unfold w117922; omega : v989661 a N ≤ w117922 a N)), w686147.1,
    w875704, ?_⟩
  rw [w000881, w974956 _ w547309]
  exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ w759951)

theorem w533122 : w372900 :=
  w347264 w109626 w996953 w250179 fun _ _ _ _ _ _ _ hG hH w837062 => w125007 hG hH w837062

end w439130.D
