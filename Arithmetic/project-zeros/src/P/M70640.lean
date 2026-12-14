module
public import P.M69642
public import P.M49581
public import P.M96835
public import P.M39231
import P.M88110
import P.M16932
import P.M86677
import P.M64247
import P.M47759
import P.M22454

@[expose] public section

open Polynomial Filter Topology
open scoped BigOperators
noncomputable section

namespace w920300.w403676.w593334

open w357961 w357961.w904492 w357961.w904492.w042289

section w206673

variable {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ}

def w698007 (D : w904492.v999155 M k) (v : Fin k) : w904492.v999155 M 1 where
  g := fun _ => D.g v
  det := fun _ => D.det v
  w560302 := fun a b hab => absurd (Subsingleton.elim a b) hab
  z := fun _ => D.z v
  R := fun _ => D.R v
  int := fun _ => D.int v

theorem w196502 (D : w904492.v999155 M k) (v : Fin k) (N : ℕ) :
    (w698007 D v).w915440 N = (w022620 (D.z v) (D.R v)).v663963 (w194193 (D.g v) (2 * D.R v) N) := by
  rw [v999155.w086221]
  show (⨅ _ : Fin 1, (w022620 (D.z v) (D.R v)).v663963 (w194193 (D.g v) (2 * D.R v) N)) = _
  exact iInf_const

theorem w134431 (D : w904492.v999155 M k) (v : Fin k) (N : ℕ) : D.w915440 N ≤ (w698007 D v).w915440 N :=
  le_iInf fun _ => iInf_le _ v

theorem w963099 (D : w904492.v999155 M k) {v w : Fin k} (h : w ≠ v) :
    (w698007 D v).w932892 (D.g w 0 1, -D.g w 0 0) := by
  have w713276 : D.g v 0 0 * D.g w 0 1 + D.g v 0 1 * -D.g w 0 0 ≠ 0 := by
    intro h0
    exact D.w560302 (Ne.symm h) (by linear_combination h0)
  refine ⟨fun h0 => w713276 ?_, fun _ => w713276⟩
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  rw [h1, h2]
  ring

theorem w913983 (D : w904492.v999155 M k) (v : Fin k) (r : Multiset (Fin k)) (hr : ∀ w ∈ r, w ≠ v)
    (n : ℕ) :
    ((w698007 D v).w915440 (n + Multiset.card r)).v663963 (w165934 (w883580.w429543 D r) n (n + Multiset.card r)) =
      (w698007 D v).w915440 n := by
  induction r using Multiset.induction_on generalizing n with
  | empty =>
    simp only [w883580.w429543, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.add_zero, w672041]
    exact v747052.Sub.w814341 _
  | cons w r ih =>
    have hw : w ≠ v := hr w (Multiset.mem_cons_self w r)
    have ih' := ih (fun u hu => hr u (Multiset.mem_cons_of_mem hu)) n
    have w724196 : w883580.w429543 D (w ::ₘ r) = w881701 (D.g w) 0 * w883580.w429543 D r := by
      simp only [w883580.w429543, Multiset.map_cons, Multiset.prod_cons]
    have hmul : w165934 (w883580.w429543 D (w ::ₘ r)) n (n + Multiset.card r + 1) =
        w271316 (D.g w 0 0) (D.g w 0 1) (n + Multiset.card r) *
          w165934 (w883580.w429543 D r) n (n + Multiset.card r) := by
      rw [w132857, w250377 _ (by have := w883580.w427630 D r; omega), w724196]
      rfl
    rw [Multiset.card_cons, ← add_assoc, hmul, ← v747052.Sub.v915491,
      (w698007 D v).w933833 (w963099 D hw), ih']

theorem w278021 (D : w904492.v999155 M k) {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m)
    (r : Multiset (Fin k)) : w883580.w111032 D e m N ≤ w883580.w111032 D e (m + r) N := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons w r ih =>
    rw [Multiset.add_cons]
    exact ih.trans (w883580.w294547 D (by rw [Multiset.card_add]; omega) w)

theorem w552490 (D : w904492.v999155 M k) (e : ℕ) (a b : Multiset (Fin k)) (n : ℕ) :
    w883580.w111032 D e (a + b) n =
      (w883580.w111032 D e a (n + Multiset.card b)).v663963 (w165934 (w883580.w429543 D b) n (n + Multiset.card b)) := by
  have hP : w883580.w429543 D (a + b) = w883580.w429543 D a * w883580.w429543 D b := by
    simp only [w883580.w429543, Multiset.map_add, Multiset.prod_add]
  rw [w883580.w111032, w883580.w111032, v747052.Sub.v915491,
    w250377 _ (by have := w883580.w427630 D b; omega), ← hP,
    show n + Multiset.card b + Multiset.card a = n + Multiset.card (a + b) by rw [Multiset.card_add]; ring]

theorem w298173 (D : w904492.v999155 M k) {e : ℕ} (he : e ≤ 2 * D.w492462 + 1) (N : ℕ) :
    w883580.w111032 D e (w883580.w868658 D) N = D.w977455 e N := by
  have hcard : Multiset.card (w883580.w868658 D) = 2 * D.w492462 := by
    rw [w883580.w868658, Multiset.card_bind, w904492.v999155.w492462, Finset.mul_sum]
    show (Finset.univ.val.map fun v => Multiset.card (Multiset.replicate (2 * D.R v) v)).sum = ∑ v, 2 * D.R v
    simp only [Multiset.card_replicate]
    rfl
  have w728137 : w883580.w429543 D (w883580.w868658 D) = D.w524508 := by
    simp [w883580.w429543, w883580.w868658, Multiset.map_bind, Multiset.prod_bind, w904492.v999155.w524508,
      Finset.prod_eq_multiset_prod]
  simp only [w883580.w111032, w728137, w904492.v999155.w977455, min_eq_left he]
  rw [hcard]

theorem w847505 (D : w904492.v999155 M k) (r : Multiset (Fin k)) : w883580.w429543 D r ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨w, -, hw⟩ := Multiset.mem_map.1 h0
  apply w043232.w793619 D w
  have h1 := congrArg (fun f => f.coeff 1) hw
  have h2 := congrArg (fun f => f.coeff 0) hw
  simp [w881701] at h1 h2
  simp [h1, h2]

theorem w033275 (D : w904492.v999155 M k) (r : Multiset (Fin k)) {n : ℕ} (A : M.Sub (Fin n)) :
    w322504.w553964 (A.map (w165934 (w883580.w429543 D r) n (n + Multiset.card r))) = w322504.w553964 A := by
  rw [w322504.w361357 (w165934 (w883580.w429543 D r) n (n + Multiset.card r)) A,
    w011500 (w847505 D r) n _ (w883580.w427630 D r), inf_bot_eq, w322504.w629957,
    add_zero]

variable [Infinite K]

theorem w206163 (D : w904492.v999155 M k) {e : ℕ} (he : e ≤ 2 * D.w492462) {m : Multiset (Fin k)}
    (hm : m ≤ w883580.w868658 D) {p : K × K} (hp : D.w932892 p) {N : ℕ} (hN : e ≤ N) :
    (w883580.w111032 D e m N).map (w781849 p N) = (D.w915440 e).map (w781849 p e) := by
  refine le_antisymm ?_ ?_
  · have h1 : w883580.w111032 D e m N ≤ D.w977455 e N := by
      have := w278021 D (e := e) (N := N) (m := m) (by omega) (w883580.w868658 D - m)
      rwa [add_tsub_cancel_of_le hm, w298173 D (by omega)] at this
    refine (v747052.Sub.v146988 _ h1).trans ?_
    rw [← D.w203641 e hp]
    exact le_iSup (fun e' => ((D.w629235 e).b e').map (w781849 p e')) N
  · obtain ⟨α, β, hαβ⟩ : ∃ α β : K, α * p.1 + β * p.2 ≠ 0 := by
      by_cases h1 : p.1 = 0
      · refine ⟨0, 1, ?_⟩
        have h2 : p.2 ≠ 0 := fun h2 => hp.1 (Prod.ext h1 h2)
        simpa using h2
      · exact ⟨1, 0, by simpa using h1⟩
    induction N, hN using Nat.le_induction with
    | base =>
      have h0 := w278021 D (e := e) (N := e) (m := 0) (by simp) m
      rw [zero_add, w883580.w892096] at h0
      exact v747052.Sub.v146988 _ h0
    | succ j hj ih =>
      refine ih.trans ?_
      rw [← v747052.Sub.w583701 (isUnit_iff_ne_zero.2 hαβ), ← w151658.w899873, ← v747052.Sub.v708928]
      exact v747052.Sub.v146988 _ (w883580.w493559 D (by omega) α β)

theorem w850482 (D : w904492.v999155 M k) {e : ℕ} (he : e ≤ 2 * D.w492462) {m : Multiset (Fin k)}
    (hm : m ≤ w883580.w868658 D) {N : ℕ} (hN : e ≤ N) :
    w322504.w553964 (w883580.w111032 D e m (N + 1)) = w322504.w553964 (w883580.w111032 D e m N) + D.w687699 e := by
  obtain ⟨p, hp⟩ := w043232.w687354 D
  have hq : D.w932892 (-p.1, -p.2) := by
    refine ⟨fun h => hp.1 ?_, fun w h => hp.2 w ?_⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
      exact Prod.ext h1 h2
    · simp only [w904492.v999155.v957874] at h ⊢
      linear_combination -h
  have hC : (w883580.w111032 D e m (N + 1)).v663963 (w271316 p.2 (-p.1) N) = w883580.w111032 D e m N :=
    w883580.w238291 D (α := p.2) (β := -p.1) hq (by omega)
  have w713276 : (p.2, -p.1) ≠ (0 : K × K) := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
    exact hp.1 (Prod.ext h2 h1)
  have w441061 : w883580.w111032 D e m (N + 1) ⊓ v747052.Sub.v663963 (w781849 p (N + 1)) ⊥ =
      (w883580.w111032 D e m N).map (w271316 p.2 (-p.1) N) := by
    rw [w599708 hp.1 N, inf_comm, ← v747052.Sub.v116500, hC]
  have hinj : w322504.w553964 ((w883580.w111032 D e m N).map (w271316 p.2 (-p.1) N)) = w322504.w553964 (w883580.w111032 D e m N) := by
    rw [w322504.w361357 (w271316 p.2 (-p.1) N) (w883580.w111032 D e m N), w151658.w974448 w713276 N,
      inf_bot_eq, w322504.w629957, add_zero]
  rw [w322504.w361357 (w781849 p (N + 1)) (w883580.w111032 D e m (N + 1)), w441061, hinj,
    w206163 D he hm hp (by omega), D.w371211 hp e]
  ring

theorem w760375 (D : w904492.v999155 M k) {e : ℕ} (he : e ≤ 2 * D.w492462) {m : Multiset (Fin k)}
    (hm : m ≤ w883580.w868658 D) {N : ℕ} (hN : e ≤ N) :
    w322504.w553964 (w883580.w111032 D e m N) = w322504.w553964 (w883580.w111032 D e m e) + (N - e : ℕ) * D.w687699 e := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [w850482 D he hm hj, ih, show j + 1 - e = (j - e) + 1 by omega]
    push_cast
    ring

end w206673

open w357961.v746865

theorem w524048 {A : v746865} {k : ℕ} (E : w494126 A k) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.w492462) (v : Fin k)
    (m : Multiset (Fin k)) (hm : m + Multiset.replicate (2 * E.R v) v ≤ w883580.w868658 E.tov999155) :
    (E.R v : ℝ) * (E.w629235 e).v857391 - (E.w629235 e).w625229 (E.g v) (E.z v) (E.R v) ≤
      w322504.w553964 (w883580.w111032 E.tov999155 e (m + Multiset.replicate (2 * E.R v) v) e) -
        w322504.w553964 (w883580.w111032 E.tov999155 e m e) := by
  classical
  set m' := m + Multiset.replicate (2 * E.R v) v with hm'
  set w433116 := w883580.w868658 E.tov999155 - m' with w220781
  have hsum : m' + w433116 = w883580.w868658 E.tov999155 := add_tsub_cancel_of_le hm
  have hmn : m ≤ w883580.w868658 E.tov999155 := le_trans (Multiset.le_add_right m _) hm
  have w810971 : Multiset.count v (w883580.w868658 E.tov999155) = 2 * E.R v := by
    rw [w883580.w868658, Multiset.count_bind]
    show ∑ w, Multiset.count v (Multiset.replicate (2 * E.R w) w) = _
    simp [Multiset.count_replicate]
  have w882862 : Multiset.count v m' = Multiset.count v m + 2 * E.R v := by
    rw [hm', Multiset.count_add, Multiset.count_replicate_self]
  have hcle := Multiset.count_le_of_le v hm
  have hvm : ∀ w ∈ m, w ≠ v := by
    rintro w hw rfl
    have := Multiset.count_pos.2 hw
    omega
  have w012822 : ∀ w ∈ w433116, w ≠ v := by
    rintro w hw rfl
    have h1 := Multiset.count_pos.2 hw
    rw [w220781, Multiset.count_sub] at h1
    omega
  have hconst : ∀ N, e ≤ N → w322504.w553964 (w883580.w111032 E.tov999155 e m' N) - w322504.w553964 (w883580.w111032 E.tov999155 e m N) =
      w322504.w553964 (w883580.w111032 E.tov999155 e m' e) - w322504.w553964 (w883580.w111032 E.tov999155 e m e) := by
    intro N hN
    rw [w760375 E.tov999155 he hm hN, w760375 E.tov999155 he hmn hN]
    ring
  have hB : ∀ n, e ≤ n + Multiset.card w433116 →
      w322504.w553964 ((E.w629235 e).b n) - w322504.w553964 ((E.w629235 e).b n ⊓
          (w022620 (E.z v) (E.R v)).v663963 (w194193 (E.g v) (2 * E.R v) n)) ≤
        w322504.w553964 (w883580.w111032 E.tov999155 e m' e) - w322504.w553964 (w883580.w111032 E.tov999155 e m e) := by
    intro n hn
    change w322504.w553964 (E.w977455 e n) - w322504.w553964 (E.w977455 e n ⊓
      (w022620 (E.z v) (E.R v)).v663963 (w194193 (E.g v) (2 * E.R v) n)) ≤ _
    have hF : w883580.w111032 E.tov999155 e m (n + Multiset.card w433116) ≤
        (w022620 (E.z v) (E.R v)).v663963 (w194193 (E.g v) (2 * E.R v) (n + Multiset.card w433116)) := by
      calc w883580.w111032 E.tov999155 e m (n + Multiset.card w433116)
          ≤ ((w698007 E.tov999155 v).w915440 (n + Multiset.card w433116 + Multiset.card m)).v663963
              (w165934 (w883580.w429543 E.tov999155 m) (n + Multiset.card w433116)
                (n + Multiset.card w433116 + Multiset.card m)) :=
            v747052.Sub.v698166 _ ((E.w600021 (by omega)).trans (w134431 E.tov999155 v _))
        _ = _ := by rw [w913983 E.tov999155 v m hvm, w196502]
    have w653367 : w883580.w111032 E.tov999155 e m (n + Multiset.card w433116) ≤
        w883580.w111032 E.tov999155 e m' (n + Multiset.card w433116) := w278021 E.tov999155 (by omega) _
    have hH : E.w977455 e n = (w883580.w111032 E.tov999155 e m' (n + Multiset.card w433116)).v663963
        (w165934 (w883580.w429543 E.tov999155 w433116) n (n + Multiset.card w433116)) := by
      rw [← w298173 E.tov999155 (by omega) n, ← hsum, w552490]
    have hY : (E.w977455 e n).map (w165934 (w883580.w429543 E.tov999155 w433116) n (n + Multiset.card w433116)) ≤
        w883580.w111032 E.tov999155 e m' (n + Multiset.card w433116) := by
      rw [hH]
      exact v747052.Sub.v142627 _ _
    have w299347 : (E.w977455 e n).map (w165934 (w883580.w429543 E.tov999155 w433116) n (n + Multiset.card w433116)) ⊓
          (w022620 (E.z v) (E.R v)).v663963 (w194193 (E.g v) (2 * E.R v) (n + Multiset.card w433116)) =
        (E.w977455 e n ⊓ (w022620 (E.z v) (E.R v)).v663963 (w194193 (E.g v) (2 * E.R v) n)).map
          (w165934 (w883580.w429543 E.tov999155 w433116) n (n + Multiset.card w433116)) := by
      rw [← v747052.Sub.w394889, ← w196502, ← w196502, w913983 E.tov999155 v w433116 w012822 n]
    have w028345 := w322504.w863387 (w883580.w111032 E.tov999155 e m' (n + Multiset.card w433116))
      ((w022620 (E.z v) (E.R v)).v663963 (w194193 (E.g v) (2 * E.R v) (n + Multiset.card w433116)))
    have w963917 := w322504.w863387
      ((E.w977455 e n).map (w165934 (w883580.w429543 E.tov999155 w433116) n (n + Multiset.card w433116)))
      ((w022620 (E.z v) (E.R v)).v663963 (w194193 (E.g v) (2 * E.R v) (n + Multiset.card w433116)))
    have hsup := w322504.w367611.monotone (sup_le_sup_right hY
      ((w022620 (E.z v) (E.R v)).v663963 (w194193 (E.g v) (2 * E.R v) (n + Multiset.card w433116))))
    have hinf := w322504.w367611.monotone (le_inf w653367 hF)
    rw [w299347, w033275, w033275] at w963917
    have hc := hconst (n + Multiset.card w433116) (by omega)
    linarith
  have hg : (E.g v).det ≠ 0 := E.det v
  have hap : Pairwise fun a b : Fin 1 => E.g v 0 0 * E.g v 0 1 ≠ E.g v 0 1 * E.g v 0 0 :=
    fun a b hab => absurd (Subsingleton.elim a b) hab
  have T1 := (E.w629235 e).w363276 (fun _ : Fin 1 => E.g v) (fun _ => hg) hap (fun _ => 2 * E.R v)
    (fun _ => w022620 (E.z v) (E.R v))
  have w074002 := (E.w629235 e).w363276 (fun _ : Fin 1 => E.g v) (fun _ => hg) hap (fun _ => 2 * E.R v)
    (fun _ => (⊤ : A.M.Sub (Fin (2 * E.R v))))
  rw [Fin.sum_univ_one] at T1 w074002
  simp only [Fin.sum_univ_one, iInf_const, v747052.Sub.v726718, inf_top_eq] at T1 w074002
  have hlim := le_of_tendsto (w074002.sub T1) (eventually_atTop.2 ⟨e, fun n hn => by
    have := hB (n + 2 * E.R v) (by omega)
    show w322504.w553964 ((E.w629235 e).b (n + 2 * E.R v)) - w322504.w553964 ((E.w629235 e).b n) -
      (w322504.w553964 ((E.w629235 e).b (n + 2 * E.R v) ⊓
        (w022620 (E.z v) (E.R v)).v663963 (w194193 (E.g v) (2 * E.R v) (n + 2 * E.R v))) -
          w322504.w553964 ((E.w629235 e).b n)) ≤
        w322504.w553964 (w883580.w111032 E.tov999155 e m' e) - w322504.w553964 (w883580.w111032 E.tov999155 e m e)
    linarith⟩)
  have w513829 := (E.w629235 e).w476950 hg (2 * E.R v)
  unfold w657597.w625229
  push_cast at w513829
  linarith

end w920300.w403676.w593334

