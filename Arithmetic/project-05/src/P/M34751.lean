module
public import P.M43031
public import P.M83965
public import P.M29790
public import P.M97612
public import P.M55810
public import P.M59710
public import P.M20965
public import P.M04016

@[expose] public section

namespace w439130.w409989.w451509

theorem w029839 {K : ℕ → ℕ} (hK : w320756 K) :
    w071449 (w744005 K) := by
  have h' := hK 9
  have he : (1 : ℝ) / (((9 : ℕ) : ℝ) + 1) = 1 / 10 := by norm_num
  rw [he] at h'
  exact w366621 (K 9) (w387988.w934940 (by norm_num) h')

theorem w703117 {K : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hK : w320756 K) (hT : w710278 T) :
    w311939 (w898079 T) ∧ w305345 (w566258 T) ∧
      w670901 (w875030 K) ∧ w243711 (w925273 K) ∧
      w071449 (w744005 K) ∧
      w062807 (w278045 (K 0)) ∧
      w057618 (w667089 (K 0)) ∧ w736104 (w599756 T) ∧
      w676085 (w547443 K) ∧ w464494 10 (w266310 (K 63)) :=
  ⟨w152334 (w964913 hT), w231327 hT,
    w660740 hK, w387778 hK, w029839 hK, 
    w148236 hK, w781445 hK, w496380 hT, w303791 hK,
    (w042453 hK).1⟩

theorem w225501 {K : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hK : Computable K) (hT : Computable₂ T) :
    Computable₂ (w414469 (w898079 T)) ∧ Computable₂ (w566258 T) ∧
      Computable (w875030 K) ∧ Computable (w278045 (K 0)) ∧
      Computable₂ (w667089 (K 0)) ∧
      Computable (fun x : ℕ × ℕ × ℕ => w599756 T x.1 x.2.1 x.2.2) ∧
      Computable (w547443 K) ∧ Computable w266310 :=
  have hR := w922666 hT
  have hP := w410902 hK
  ⟨w224164 hR.2.1, hR.2.2.1, w360541 hK, hP.1, hP.2.1, hR.2.2.2, hP.2.2,
    w376446⟩

end w439130.w409989.w451509
