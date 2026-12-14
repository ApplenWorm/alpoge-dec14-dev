import P.M21353
import P.M26163
import P.M65318
import P.M88021
import P.M68965
import P.M78569
import P.M98778
import P.M40876
import P.M95459

noncomputable section

namespace w403962.w897473

open w439130 w439130.D

theorem w108470 {w930378 : ℕ → ℕ → ℕ → ℕ} (hF : w060578 w930378) (hA : w331805)
    (hP : w502628) {a N d J₀ Q : ℕ}
    (hO : w763284 d (Fin 5) (Fin 2) 2 1 (w231904 a N d) J₀ Q) :
    w745676 a N d ((w930378 a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  obtain ⟨J, w452882, m0, z, w796490, M, w632629, w417636, w551961, hz, hρ, hnx, hγ, w646646, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst (lt_of_not_ge hlt)
  obtain ⟨p, _, σ, w729626, hkp, -, w573381⟩ := hO F hd J z (w611698 w452882 m0) (fun _ => 0)
    (fun _ => w687239 a N + 1) (fun l => w796490 * w303618 a l)
    (fun _ => d * w687239 a N * w796490) M w632629 w417636 hz hρ
    (fun _ _ => ⟨(D.w669024 a N).trans
      (D.w101412 a N d), hnx, by positivity, hγ⟩) w646646 hMk
  have hk : w427858 a N < p :=
    (D.w101412 a N d).trans_lt hkp
  obtain ⟨w161820, w779249, w713276⟩ := hP a N d (w231904 a N d) p σ w452882 m0 z w796490 w551961
    (D.w056491 a N d) fun i => by
      obtain ⟨α', β', w952561, w736285, w730030, w254759, hxz, hx, hm, w000881⟩ := hp p (σ i) w729626 hkp
      exact hA a N p hk (w452882.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β'
        w952561 w736285 w730030 w254759 hxz hx hm w000881
  exact w713276 (w573381 w161820 w779249)

def w574851 (B w949398 : ℕ → ℕ) (w930378 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  w930378 a N d * (B (w949398 (w231904 a N d)) +
    (B (w949398 (w231904 a N d)) + 1) * w949398 (w231904 a N d) + 1)

theorem w706350 {B w949398 : ℕ → ℕ} {w930378 : ℕ → ℕ → ℕ → ℕ} (hB : w109773 B)
    (hO : w872128 w949398)
    (hF : w060578 w930378) (hA : w331805) (hP : w502628) :
    w151421 (w574851 B w949398 w930378) := by
  intro a N d
  have h5 := D.w319583 a N d
  have w378989 := D.w407240 a N d
  generalize hk : w231904 a N d = k at h5 w378989
  have w058584 : k ≤ w949398 k := le_trans (by nlinarith) (hO.1 k)
  have hc : w763284 d (Fin 5) (Fin 2) 2 1 k (B (w949398 k)) ((B (w949398 k) + 1) * w949398 k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by simp; omega) (by simp; omega) (by omega) (by norm_num)
      (by omega) (by omega)
      (hB _ _ _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega) (by norm_num) (by omega)
        (by omega))
  subst hk
  exact w108470 hF hA hP hc

theorem w017148 : w331805 :=
  w400933 w902490

def w810912 (w729349 : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  w574851 w658245 w693281.w713114 (w562881 w729349)

def w161060 : ℕ → ℕ → ℕ → ℕ := w810912 w322994

theorem w155288 : w151421 w161060 :=
  w706350 w540990 w693281.w631426 w772490
    w017148 w874211

theorem w305037 : w227225 :=
  fun a N d => ⟨_, w155288 a N d⟩

end w403962.w897473
