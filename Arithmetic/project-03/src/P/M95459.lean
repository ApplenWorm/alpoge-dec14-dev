import P.M55809
import P.M98778

noncomputable section
namespace w439130.D
open NumberField Polynomial w357961 w357961.w560388.w846893
open w357961.w080701 (w702044)

theorem w117629 (a N : ℕ) : 5 ≤ w117922 a N := Nat.le_add_left 5 _

theorem w669024 (a N : ℕ) : v989661 a N + 1 ≤ w117922 a N := by
  unfold w117922
  generalize 100 * a ^ 2 * N ^ 4 = X
  omega

theorem w101412 (a N d : ℕ) : w117922 a N ≤ w040448 a N d := by
  unfold w040448
  nlinarith [Nat.zero_le (w117922 a N)]

theorem w056491 (a N d : ℕ) : 2 * d * w117922 a N ≤ w040448 a N d := by
  unfold w040448
  nlinarith [Nat.zero_le (w117922 a N)]

theorem w407240 (a N d : ℕ) : 5 * d ≤ w040448 a N d := by
  have := w117629 a N
  unfold w040448
  nlinarith

theorem w319583 (a N d : ℕ) : 5 ≤ w040448 a N d := le_trans (w117629 a N) (w101412 a N d)

theorem w108470 {w930378 : ℕ → ℕ → ℕ → ℕ} (hF : w448908 w930378) (hA : w703221) (hP : w376296) {a N d J₀ Q : ℕ}
    (hO : w763284 d (Fin 5) (Fin 2) 2 1 (w040448 a N d) J₀ Q) :
    w745676 a N d ((w930378 a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  obtain ⟨J, w452882, m0, z, w796490, M, w632629, w417636, w551961, hz, hρ, hnx, hγ, w646646, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst hlt'
  obtain ⟨p, hpp, σ, w729626, hkp, -, w573381⟩ := hO F hd J z (w687699 w452882 m0) (fun _ => 0) (fun _ => v989661 a N + 1)
    (fun l => w796490 * wt a l) (fun _ => d * v989661 a N * w796490) M w632629 w417636 hz hρ
    (fun j _ => ⟨le_trans (w669024 a N) (w101412 a N d), hnx, by positivity, hγ⟩)
    w646646 hMk
  have hk : w117922 a N < p := lt_of_le_of_lt (w101412 a N d) hkp
  obtain ⟨w161820, w779249, w713276⟩ := hP a N d (w040448 a N d) p σ w452882 m0 z w796490 w551961 (w056491 a N d) fun i => by
    obtain ⟨α', β', w952561, w736285, w730030, w254759, hxz, hx, hm, w000881⟩ := hp p (σ i) w729626 hkp
    exact hA a N p hk (w452882.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β' w952561 w736285 w730030 w254759 hxz hx hm w000881
  exact w713276 (w573381 w161820 w779249)

theorem w813544 {w468242 w949398 : ℕ → ℕ} (hC : w574104 w468242) (hO : w872128 w949398) (d k : ℕ) (hk : 5 * d ≤ k) (w053627 : 5 ≤ k) :
    ∃ 𝒯 : List w673368, (∀ T ∈ 𝒯, T.v855993 ∧ T.k ≤ w468242 (w949398 k)) ∧ ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.w165908 J₀ Q) →
      w763284 d (Fin 5) (Fin 2) 2 1 k ((J₀ + Q + 1) * w468242 (w949398 k)) (((Q + 1) * w468242 (w949398 k) + 1) * w949398 k) := by
  have hs := hO.1 k
  have w058584 : k ≤ w949398 k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (w949398 k)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega)
  refine ⟨𝒯, hT, fun J₀ Q hH => ?_⟩
  exact hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
    (by omega) (by norm_num) (by omega) (by omega) (h J₀ Q hH)

theorem w785588 {w468242 w949398 : ℕ → ℕ} {w930378 : ℕ → ℕ → ℕ → ℕ} (hM : v700657) (hC : w574104 w468242) (hO : w872128 w949398)
    (hF : w448908 w930378) (hA : w703221) (hP : w376296) : w227225 := by
  intro a N d
  obtain ⟨𝒯, hT, h⟩ := w813544 hC hO d (w040448 a N d) (w407240 a N d) (w319583 a N d)
  obtain ⟨J₀, Q, hH⟩ := w019570 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, w108470 hF hA hP (h J₀ Q hH)⟩

end w439130.D

namespace w439130.D

def w272355 (B w949398 : ℕ → ℕ) (w930378 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  w930378 a N d * (B (w949398 (w040448 a N d)) + (B (w949398 (w040448 a N d)) + 1) * w949398 (w040448 a N d) + 1)

theorem w706350 {B w949398 : ℕ → ℕ} {w930378 : ℕ → ℕ → ℕ → ℕ} (hB : w109773 B) (hO : w872128 w949398)
    (hF : w448908 w930378) (hA : w703221) (hP : w376296) : w151421 (w272355 B w949398 w930378) := by
  intro a N d
  have h5 := w319583 a N d
  have w378989 := w407240 a N d
  generalize hk : w040448 a N d = k at h5 w378989
  have hs := hO.1 k
  have w058584 : k ≤ w949398 k := le_trans (by nlinarith) hs
  have hc : w763284 d (Fin 5) (Fin 2) 2 1 k (B (w949398 k)) ((B (w949398 k) + 1) * w949398 k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
      (by omega) (by norm_num) (by omega) (by omega)
      (hB _ _ _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega))
  subst hk
  exact w108470 hF hA hP hc

end w439130.D
