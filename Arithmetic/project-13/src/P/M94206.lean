import P.M35784
import P.M96875
import P.M92991

namespace w439130.w906888.w487073
open NumberField Module

private theorem w904142 (F : Type) [Field F] [NumberField F] : 0 ≤ w836812 F := by
  unfold w836812
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem w131588 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith

theorem w638647 : w155274 := by
  intro F _ _
  have hd := w131588 F
  have hD : 1 ≤ 1 + w836812 F := by linarith [w904142 F]
  refine ⟨by simp [w067547, w697787], fun B => ⟨?_, ?_, fun B' hB => ?_⟩⟩
  · unfold w067547
    linarith [one_le_pow₀ (n := B) hd]
  · unfold v088870 w067547
    ring
  · unfold w067547
    exact add_le_add (pow_le_pow_right₀ hd hB) le_rfl

end w439130.w906888.w487073

noncomputable section
namespace w439130.v262029.w945044
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w966260.w249689 w439130.w906888
  w439130.w906888.w487073 w439130.V.v801307.w468141
open w439130.V.v801307 (w363468)

namespace w358976

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem w939126 {ω : ι → ℝ} {t c : ℝ} (ht : ∀ l, ω l ≤ t) (w846707 : 0 ≤ t) {Q : v129527 K dep}
    (hQ : Q ∈ w271546 p dep K 1 c) : Q ∈ w271546 p dep K ω (t * c) := by
  rw [w606670] at hQ ⊢
  intro a ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hQ a ha) w846707)
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, one_mul,
      nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have w672845 : 0 ≤ w269440 p v := by unfold w269440; positivity
  have := mul_le_mul_of_nonneg_right (ht v.1.1) w672845
  have ha0 : (0 : ℝ) ≤ a v := Nat.cast_nonneg _
  nlinarith
end degrees

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [CharP K p] in
theorem w666800 (m : ℕ) {ι : Type} (x : w300491 p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (w199037 p (fun _ : ι => m + 1) K P) =
        eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (w199037 p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, w075015, map_pow, aeval_X]
    exact congrArg (· ^ p ^ m) (w695311 _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem w233588 (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (w280455 K m) P) := by
  have h : eval z P = eval₂ (RingHom.id _) z P := rfl
  rw [← w567809, h, eval₂_comp_left, eval_map]
  rfl

theorem w444929 {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (w295639 : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (w295639 h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))
end values

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (e : σ → α) (E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem w613569 (m k : ℕ) (hk : 1 ≤ k) (q : β ⊕ Unit ⊕ μ × μ) :
    w199037 p (fun _ : v409706 α β μ => m + 1) K (map (w280455 K m) (w101214 den num e E mon q)) ∈
      w783971 p K (m + 1) k (fun i => eval₂ (WittVector.map C)
          (w317477 p (fun _ : v409706 α β μ => m + 1) K)
        (w101214 den num e E mon i)) := by
  have h := w342021 (p := p) (K := K) m k hk (w101214 den num e E mon) (fun _ => id) q
  rwa [rename_id] at h

omit [CharP K p] in
theorem w341184 (n : ℕ) (l : β) :
    WittVector.map (pull p K n (Sum.inl : α ⊕ β → v409706 α β μ)).toRingHom (rel p K n den num l) =
      eval₂ (WittVector.map C) (w317477 p (fun _ : v409706 α β μ => n) K)
          (w101214 den num e E mon (.inl l)) := by
  simp only [rel, w092630, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
      w003238,
    w634049, w101214, eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]
end relations

end w358976

open w358976 in
set_option maxHeartbeats 1000000 in
theorem w799209 : w358976 := by
  intro w564485 N n k a a' κ E hn G k' hk' p _ α β σ μ _ _ _ _ den num e u mon τ γ' t s γ hden w295639
      hsurj w551961 w965594 w387345
    w225853 w528902 w591162 w884442 x hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, -, -, w887421, -⟩ := w564485 p (w080701.w702044 p) (m + 1)
  set S := a + a' + κ + E + k + N + G + 4 with hS
  have w962639 : S * S ≤ k' := by
    have h1 : S * S ≤ S ^ 3 := by nlinarith
    omega
  have w530810 : E * N ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have w490300 : (a' + G) * (κ + 2) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have w302204 : k + 1 ≤ S := by omega
  have hS1 : 4 ≤ S := by omega
  have w083233 : k + E * N + 2 * ((a' + G) * (κ + 2)) ≤ k' := by nlinarith
  have w578897 : 1 ≤ k' := by nlinarith
  have w058584 : k ≤ k' := by nlinarith
  have hak : a + k + 1 ≤ k' := by nlinarith
  set c₀ := (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k with hc₀
  have w119138 : a + k ≤ c₀ := by omega
  have w123054 : E * N ≤ c₀ := by
    have h1 : E * N ≤ (E + 1) * (N + 1) * (κ + 1) * (a' + 1) := by
      calc E * N ≤ (E + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (E + 1) * (N + 1) * ((κ + 1) * (a' + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
        _ = _ := by ring
    omega
  have w846707 : 0 ≤ t := (w551961 (.inl (.inl u))).trans (w965594 (.inl u))
  have w655933 : ((k + E * N + 2 * ((a' + G) * (κ + 2)) : ℕ) : ℝ) ≤ k' := by exact_mod_cast w083233
  push_cast at w655933
  have w047600 : (a : ℝ) + k + 1 ≤ k' := by exact_mod_cast hak
  have w753054 : (k : ℝ) ≤ k' := by exact_mod_cast w058584
  have w940116 : ((a : ℝ) + k) ≤ c₀ := by exact_mod_cast w119138
  have w150505 : ((E : ℝ) * N) ≤ c₀ := by exact_mod_cast w123054
  have w076856 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w336326 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have w736210 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have w916769 : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  unfold w363468 at w225853
  obtain ⟨𝒳, w015779, w048716, hloc, h, w767044, hhom, htop⟩ := w225853
  set r : w300491 p (β ⊕ Unit ⊕ μ × μ) (v129527 (w080701.w702044 p) fun _ : v409706 α β μ => m + 1) := fun i =>
    eval₂ (WittVector.map C) (w317477 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p))
      (w101214 den num e E mon i) with hr
  set U : ℕ → Unit → v129527 (w080701.w702044 p) (fun _ : v409706 α β μ => m + 1) := fun j _ =>
    w199037 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p)
            (X (w632513 (β := β) (μ := μ) u j)) ^
      w001111 a G j with hU
  set w625294 := w783971 p (w080701.w702044 p) (m + 1) k' r with w271105
  set Z := fun j => null p (w080701.w702044 p) (m + 1) k' r τ γ U j with w512847
  have hx' : ∀ Q ∈ Z 3, ev (w080701.w702044 p) (fun _ : v409706 α β μ => m + 1) x Q = 0 := hx
  set w034423 := fun l : v409706 α β μ => w199037 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p)
      (X l) with w817308
  set w381785 := w199037 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p)
    (rename (Sum.inl ∘ Sum.inl) (map (w280455 (w080701.w702044 p) m) den)) with w826361
  set w448691 := w199037 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p)
    (rename (fun s => (Sum.inl (Sum.inl (e s)) : v409706 α β μ)) h) with w954584
  set P := pull p (w080701.w702044 p) (m + 1) (Sum.inl : α ⊕ β → v409706 α β μ) with hP
  have w319909 := w887421 (Sum.inl : α ⊕ β → v409706 α β μ) Sum.inl_injective
  have hR1 : w034423 (.inr (.inl 1)) - (1 + w034423 (.inr (.inl 0)) * w381785 ^ E) ∈ w625294 := by
    have h1 := w613569 den num e E mon m k' w578897 (.inr (.inl ()))
    simp only [w101214, map_sub, map_add, map_one, map_mul, map_pow, map_X, map_rename] at h1
    exact h1
  have w870891 : ∀ b j, w034423 (.inr (.inr (.inr (b, j, true)))) - (w034423 (.inr (.inr (.inl b))) *
      w199037 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p)
        (rename (fun s => (Sum.inl (Sum.inl (e s)) : v409706 α β μ))
            (monomial (mon j) (1 : w080701.w702044 p))) +
      w034423 (.inr (.inl 2)) * w034423 (.inr (.inr (.inr (b, j, false))))) ∈ w625294 := by
    intro b j
    have h1 := w613569 den num e E mon m k' w578897 (.inr (.inr (b, j)))
    simp only [w101214, map_sub, map_add, map_mul, map_X, map_rename, map_monomial, map_one,
      Function.comp_def] at h1
    exact h1
  have w261715 : ∀ (ω : v409706 α β μ → ℝ) c A,
      A ∈ w271546 p (fun _ : α ⊕ β => m + 1) (w080701.w702044 p) (ω ∘ Sum.inl) c →
      P A ∈ w271546 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p) ω c :=
          fun ω c A hA => w319909.1 ω c A hA
  have hP1 : ∀ c A, A ∈ w271546 p (fun _ : α ⊕ β => m + 1) (w080701.w702044 p) 1 c →
      P A ∈ w271546 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p) 1 c :=
          fun c A hA => w319909.1 1 c A hA
  have w689754 : ∀ f : MvPolynomial (α ⊕ β) (w080701.w702044 p),
      P (w199037 p _ (w080701.w702044 p) f) = w199037 p _ (w080701.w702044 p) (rename Sum.inl f) := w319909.2.2.2.1
  have w151981 : (w783971 p (w080701.w702044 p) (m + 1) k (rel p (w080701.w702044 p) (m + 1) den num)).map
      P.toLinearMap ≤ w625294 :=
    (Submodule.map_mono (w304678 w058584 _)).trans
        (w319909.2.2.2.2 (Sum.inl : β → β ⊕ Unit ⊕ μ × μ) _ r k'
      Sum.inl_injective fun l j _ => by rw [w341184 den num e E mon (m + 1) l])
  have w224487 : ∀ (M : Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : α ⊕ β => m + 1))
      (c : ℝ) A,
      A ∈ M * w271546 p (fun _ : α ⊕ β => m + 1) (w080701.w702044 p) 1 c →
        P A ∈ M.map P.toLinearMap * w271546 p (fun _ : v409706 α β μ => m + 1)
            (w080701.w702044 p) 1 c := by
    intro M c A hA
    have h1 := Submodule.mem_map_of_mem (f := P.toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl ((Submodule.map_le_iff_le_comap (f := P.toLinearMap)
      (q := w271546 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p) 1 c)).2 fun B hB =>
          hP1 c B hB) h1
  have w344368 : P (w445050 p (w080701.w702044 p) (m + 1) (β := β) den) = w381785 := by
    rw [w372345, w689754, rename_rename]
  have w577635 : P (w397321 p (w080701.w702044 p) (m + 1) (β := β) u) = w034423 (.inl (.inl u)) := by
    rw [w264736, w689754, rename_X]
  have w627885 : P (w199037 p _ (w080701.w702044 p) (rename (fun s => Sum.inl (e s)) h)) = w448691 := by
    rw [w689754, rename_rename]
    rfl
  have hX1 : ∀ l, w034423 l ∈ w271546 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p) 1 1 := fun l => by
    simpa using w786542 (p := p) (K := w080701.w702044 p) m (1 : v409706 α β μ → ℝ) l
        (by norm_num)
  have w041117 : ∀ l, w034423 l ∈ w271546 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p) τ (τ l) :=
    fun l => w786542 m τ l (w551961 l)
  have w695990 : (rename (Sum.inl ∘ Sum.inl : α → v409706 α β μ)
      (map (w280455 (w080701.w702044 p) m) den)).totalDegree ≤ N :=
    (totalDegree_rename_le _ _).trans ((w889084 _ den).trans hden)
  have w837071 : w381785 ∈ w271546 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p) 1 N := by
    refine w896042 ?_ (w094907 m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast w695990
  have w696204 : w381785 ∈ w271546 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p) τ (t * N) := by
    refine w896042 ?_ (w094907 m _ τ t w846707 fun l hl => ?_)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast w695990) w846707
    · classical
      obtain ⟨l₀, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hl)
      exact w965594 _
  have w990671 : w448691 ∈ w271546 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p) 1 κ := by
    refine w896042 ?_ (w094907 m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans hhom.totalDegree_le
  have w864285 : w397321 p (w080701.w702044 p) (m + 1) (β := β) u ∈ w271546 p (fun _ : α ⊕ β => m + 1)
      (w080701.w702044 p) 1 1 := by
    rw [w264736]
    simpa using w786542 (p := p) (K := w080701.w702044 p) m (1 : α ⊕ β → ℝ) (.inl u)
        (by norm_num)
  have w416294 : ∀ f, U 0 f = w034423 (.inr (.inl 1)) := fun _ => pow_one _
  have w721042 : ∀ f, U 1 f = w034423 (.inl (.inl u)) ^ a := fun _ => rfl
  have w315701 : ∀ f, U 2 f = w034423 (.inr (.inl 2)) ^ G := fun _ => rfl
  have w443195 : ∀ Q ∈ 𝒳, P Q ∈ Z 2 := by
    intro Q hQ
    obtain ⟨B, hB, w641823⟩ := hloc Q hQ
    have w722820 : Q - w397321 p (w080701.w702044 p) (m + 1) (β := β) u ^ a * B ∈
        w271546 p (fun _ : α ⊕ β => m + 1) (w080701.w702044 p) 1 (a + k) :=
      sub_mem (w896042 (by linarith) (w015779 hQ))
        (w896042 (le_of_eq (by ring)) (w294710 (w539713 w864285 a) hB))
    have w768970 : P (Q - w397321 p (w080701.w702044 p) (m + 1) (β := β) u ^ a * B) =
        P Q - w034423 (.inl (.inl u)) ^ a * P B := by
      rw [map_sub, map_mul, map_pow, w577635]
    have w101366 : w381785 ^ E * P (Q - w397321 p (w080701.w702044 p) (m + 1) (β := β) u ^ a * B) ∈
        w625294 * w271546 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p) 1 k := by
      have h1 := w224487 _ k _ w641823
      rw [map_mul, map_pow, w344368] at h1
      exact mul_le_mul' w151981 le_rfl h1
    have w079372 : P (Q - w397321 p (w080701.w702044 p) (m + 1) (β := β) u ^ a * B) ∈ Z 1 := by
      refine w444601 (j := 0) (w896042 (by linarith) (hP1 _ _ w722820)) ?_ fun f => ?_
      · have h1 := w261715 τ _ _ (w939126 (ω := τ ∘ Sum.inl) (fun l => w965594 l) w846707 w722820)
        refine w896042 ?_ h1
        nlinarith
      · rw [w416294 f]
        exact w398150 le_sup_left le_rfl
            (w256114 (N := w625294) le_rfl (k := 0)
          (w375598 le_rfl hR1) (hX1 _) (hP1 _ _ w722820) w101366 (by linarith) (by linarith)
              (by linarith))
    refine w444601 (j := 1) (w896042 w753054 (hP1 _ _ (w015779 hQ)))
      (w896042 w591162 (w261715 τ _ _ (w048716 hQ))) fun f => ?_
    rw [w721042 f, show P Q = w034423 (.inl (.inl u)) ^ a * P B + P
        (Q - w397321 p (w080701.w702044 p) (m + 1) (β := β) u ^ a * B)
      by rw [w768970]; ring]
    refine add_mem ?_ (w375598 (by linarith) (Submodule.mem_sup_right w079372))
    exact w398150 (le_sup_left.trans le_sup_left) (w896042 w753054)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (hP1 _ _ hB))
  have hV : 𝒳.map P.toLinearMap ≤ Z 2 := Submodule.map_le_iff_le_comap.2 fun Q hQ => w443195 Q hQ
  have w578022 : w381785 ^ E * w448691 ^ a' ∈ (Z 2 ⊔ w625294) * w271546 p (fun _ : v409706 α β μ => m + 1)
      (w080701.w702044 p) 1 k := by
    have h1 := w224487 _ k _ htop
    rw [map_mul, map_pow, map_pow, w344368, w627885, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup hV w151981) le_rfl h1
  set α' := fun j : μ => h.coeff (mon j) with hα'
  have w690706 : w448691 = ∑ j, α' j • w199037 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : v409706 α β μ))
          (monomial (mon j) (1 : w080701.w702044 p))) := by
    have h1 := congrArg (fun F => w199037 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : v409706 α β μ)) F))
          (w444929 mon w295639 hsurj hhom)
    simp only [map_sum, map_smul] at h1
    exact h1
  have w703883 : ∀ (b : μ) (flag : Bool), ∑ j, α' j • w034423 (.inr (.inr (.inr (b, j, flag)))) ∈
      w271546 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p) 1 1 :=
    fun b flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hX1 _)
  have w690720 : (1 : ℝ) ≤ κ + 2 := by linarith
  have hlast : ∀ b : μ, w381785 ^ E * (∑ j, α' j • w034423 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) ∈
      Z 3 := by
    intro b
    have hrel : ∑ j, α' j • w034423 (.inr (.inr (.inr (b, j, true)))) - (w034423 (.inr (.inr (.inl b))) * w448691 +
        w034423 (.inr (.inl 2)) * ∑ j, α' j • w034423 (.inr (.inr (.inr (b, j, false))))) ∈ w625294 := by
      rw [w690706, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
      exact Submodule.smul_mem _ _ (w870891 b j)
    have hx2 : w034423 (.inr (.inr (.inl b))) * w448691 ∈ w271546 p (fun _ : v409706 α β μ => m + 1)
        (w080701.w702044 p) 1 (κ + 2) :=
      w896042 (by linarith) (w294710 (hX1 _) w990671)
    have hz2 : w034423 (.inr (.inl 2)) * ∑ j, α' j • w034423 (.inr (.inr (.inr (b, j, false)))) ∈
        w271546 p (fun _ : v409706 α β μ => m + 1) (w080701.w702044 p) 1 (κ + 2) :=
      w896042 (by linarith) (w294710 (hX1 _) (w703883 b false))
    have hdiff := w615887 (M := w625294) (by linarith)
        (w896042 (by linarith) (w703883 b true))
      (add_mem hx2 hz2) hrel (a' + G)
    refine w444601 (j := 2) ?_ ?_ fun f => ?_
    · refine w896042 ?_ (w294710 (w539713 w837071 E) (w539713 (w703883 b true) (a' + G)))
      push_cast
      nlinarith
    · refine w896042 ?_ (w294710 (w539713 w696204 E) (w539713 (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (w896042 (w387345 b j) (w041117 _))) (a' + G)))
      push_cast
      nlinarith
    rw [w315701 f, show w381785 ^ E * (∑ j, α' j • w034423 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) =
      ((∑ j, α' j • w034423 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) - (w034423
          (.inr (.inr (.inl b))) * w448691 +
        w034423 (.inr (.inl 2)) * ∑ j, α' j • w034423
                 (.inr (.inr (.inr (b, j, false))))) ^ (a' + G)) * w381785 ^ E +
      w381785 ^ E * (w034423 (.inr (.inr (.inl b))) * w448691 +
        w034423 (.inr (.inl 2)) * ∑ j, α' j • w034423 (.inr (.inr (.inr (b, j, false))))) ^ (a' + G) by ring]
    refine add_mem (w500730 (le_sup_right.trans le_sup_left) ?_
        (w413573 hdiff (w539713 w837071 E)))
      ?_
    · push_cast
      nlinarith
    rw [add_pow, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have w660186 : i ≤ a' + G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show ∀ y z : v129527 (w080701.w702044 p) (fun _ : v409706 α β μ => m + 1),
        w381785 ^ E * (y ^ i * z ^ (a' + G - i) *
      ((a' + G).choose i : v129527 (w080701.w702044 p) (fun _ : v409706 α β μ => m + 1))) =
        (a' + G).choose i • (w381785 ^ E * (y ^ i * z ^ (a' + G - i))) from fun y z => by
          rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    by_cases hi' : a' ≤ i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
      rw [show ∀ y z : v129527 (w080701.w702044 p) (fun _ : v409706 α β μ => m + 1),
          w381785 ^ E * ((y * w448691) ^ (a' + j) * z ^ (a' + G - (a' + j))) =
        (w381785 ^ E * w448691 ^ a') * (y ^ (a' + j) * w448691 ^ j * z ^ (a' + G - (a' + j))) from fun y
                 z => by ring]
      refine w500730 (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_
        (w413573 w578022 (w294710 (w294710 (w539713 (hX1 _) _) (w539713 w990671 j))
            (w539713 hz2 _)))
      have hc : ((a' + G - (a' + j) : ℕ) : ℝ) = G - j := by
        rw [Nat.cast_sub w660186]
        push_cast
        ring
      rw [hc]
      push_cast
      have w439445 : (j : ℝ) ≤ G := by exact_mod_cast (show j ≤ G by omega)
      nlinarith
    · push Not at hi'
      obtain ⟨q, hq⟩ : ∃ q, a' + G - i = G + q := ⟨a' + G - i - G, by omega⟩
      rw [hq, show ∀ y z : v129527 (w080701.w702044 p) (fun _ : v409706 α β μ => m + 1),
        w381785 ^ E * (y ^ i * (w034423 (.inr (.inl 2)) * z) ^ (G + q)) =
          w034423 (.inr (.inl 2)) ^ G * (w381785 ^ E * y ^ i * z ^ G * (w034423 (.inr (.inl 2)) * z) ^ q) from
                   fun y z => by ring]
      refine w398150 (le_sup_left.trans le_sup_left) (w896042 ?_)
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
          (w294710 (w294710 (w294710 (w539713 w837071 E) (w539713 hx2 i)) (w539713 (w703883 b false) G))
              (w539713 hz2 q)))
      have w009213 : (i : ℝ) + G + q = a' + G := by exact_mod_cast (show i + G + q = a' + G by omega)
      nlinarith
  have w655024 : ∀ l, ev (w080701.w702044 p) (fun _ : v409706 α β μ => m + 1) x (w034423 l) =
      (x l).coeff 0 ^ p ^ m :=
    fun l => by rw [w817308, w666800, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  by_contra hcon
  rw [WittVector.mul_coeff_zero] at hcon
  have w567160 : (eval (fun l => x (.inl (.inl l))) den).coeff 0 ≠ 0 := left_ne_zero_of_mul hcon
  have w090100 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det ≠ 0 := by
    have w557112 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := w080701.w702044 p))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true)))))).symm
    rw [w557112]
    exact right_ne_zero_of_mul hcon
  have hα0 : α' ≠ 0 := by
    intro h0
    apply w767044
    rw [w444929 mon w295639 hsurj hhom]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show h.coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have w908846 : ∃ b, ∑ j, α' j * (x (.inr (.inr (.inr (b, j, true))))).coeff 0 ^ p ^ m ≠ 0 := by
    by_contra w264725
    push Not at w264725
    have w025206 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff
        0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨α', hα0, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← w264725 b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have w613992 := RingHom.map_det (iterateFrobenius (w080701.w702044 p) p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0)
    have h1 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff
        0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, w613992]
      exact w025206
    exact w090100 ((pow_eq_zero_iff hp0).1 h1)
  obtain ⟨b, hb⟩ := w908846
  have w000881 := hx' _ (hlast b)
  rw [map_mul, map_pow, map_pow] at w000881
  refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_) w000881
  · rw [w826361, w666800, eval_rename]
    have h2 := pow_ne_zero (p ^ m) w567160
    rw [w233588] at h2
    exact h2
  · rw [map_sum]
    simp only [map_smul, smul_eq_mul, w655024]
    exact hb

end w439130.v262029.w945044

end
