module
public import P.M85227
public import P.M58202
public import P.M75839
public import P.M73749
public import P.M52415

@[expose] public section

noncomputable section

namespace w920300.w196431.w578569

open w357961

universe u

section w673210

theorem w947243 {I : Finset v642603} {a b : v257026 v642603} : w253013 I a b ↔ ∀ n ∈ I, a n = b n := by
  unfold w253013
  rw [Setoid.ker_def]
  exact ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

theorem w741378 {I : Finset v642603} {a b : v257026 v642603} : v187697 I a b ↔ ∀ n ∉ I, a n = b n := by
  unfold v187697
  rw [Setoid.ker_def]
  exact ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

variable {σ : Equiv.Perm v642603} {s : Equiv.Perm (v257026 v642603)}

theorem w907657 (hs : ∀ (ω : v257026 v642603) (n : v642603), (s ω (σ n) : ℕ) = ω n) (ω : v257026 v642603) (n : v642603) :
    (s.symm ω n : ℕ) = ω (σ n) := by
  have := hs (s.symm ω) n
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

theorem v161983 (hs : ∀ (ω : v257026 v642603) (n : v642603), (s ω (σ n) : ℕ) = ω n) (ω : v257026 v642603) (m : v642603) :
    (s ω m : ℕ) = ω (σ.symm m) :=
  (w225091.w282254 (s ω) (σ.apply_symm_apply m)).symm.trans (hs ω (σ.symm m))

theorem w145905 {I : Finset v642603} {x : w142571 v642603} (hx : x.w892331 I)
    (hs : ∀ (ω : v257026 v642603) (n : v642603), (s ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = v642603.v602423 0 n) :
    x.v003468 0 = x.move s := by
  have w365556 : ∀ ω : v257026 v642603, w253013 I (s.symm ω) (v642603.v163401 0 ω) := fun ω =>
    w947243.2 fun n hn => Fin.ext ((w907657 hs ω n).trans (w225091.w282254 ω (hσ n hn)))
  have hoff : ∀ ω ω' : v257026 v642603,
      v187697 I (s.symm ω) (s.symm ω') ↔ ∀ m ∉ I.image (v642603.v602423 0), ω m = ω' m := by
    intro ω ω'
    rw [w741378]
    constructor
    · intro h m hm
      have hn : σ.symm m ∉ I := fun hn =>
        hm (Finset.mem_image.2 ⟨_, hn, by rw [← hσ _ hn, σ.apply_symm_apply]⟩)
      have e := congrArg Fin.val (h _ hn)
      rw [w907657 hs, w907657 hs] at e
      exact Fin.ext ((w225091.w282254 ω (σ.apply_symm_apply m)).symm.trans
        (e.trans (w225091.w282254 ω' (σ.apply_symm_apply m))))
    · intro h n hn
      have hm : σ n ∉ I.image (v642603.v602423 0) := by
        intro hm
        obtain ⟨k, hk, w759457⟩ := Finset.mem_image.1 hm
        rw [← hσ k hk] at w759457
        obtain rfl := σ.injective w759457
        exact hn hk
      exact Fin.ext ((w907657 hs ω n).trans ((congrArg Fin.val (h _ hm)).trans (w907657 hs ω' n).symm))
  have w313408 : ∀ ω ω' : v257026 v642603, (v187697 I (v642603.v163401 0 ω) (v642603.v163401 0 ω') ∧ v642603.w546186 0 ω ω') ↔
      ∀ m ∉ I.image (v642603.v602423 0), ω m = ω' m := by
    intro ω ω'
    rw [w741378]
    unfold v642603.w546186
    rw [Setoid.ker_def]
    constructor
    · rintro ⟨h, h'⟩ m hm
      by_cases hc : ∃ k, v642603.v602423 0 k = m
      · obtain ⟨k, rfl⟩ := hc
        exact h k fun hk => hm (Finset.mem_image_of_mem _ hk)
      · push_neg at hc
        exact congrFun h' ⟨m, hc⟩
    · intro h
      refine ⟨fun n hn => h _ fun hm => hn ?_, funext fun m => h _ fun hm => ?_⟩
      · obtain ⟨k, hk, w759457⟩ := Finset.mem_image.1 hm
        rw [(v642603.w613597 w759457).2] at hk
        exact hk
      · obtain ⟨k, -, w759457⟩ := Finset.mem_image.1 hm
        exact m.2 k w759457
  funext t
  by_cases ht : t ≤ 0
  · have hY : v973332.w662836 (x.v377247 I t) I := by
      show w253013 I ≤ x t ⊔ w253013 I
      exact le_sup_right
    simp only [w142571.v003468, w142571.move, if_pos ht]
    rw [hx.neg t ht, show ∀ Y : v973332 v642603, v973332.move s Y = Setoid.comap s.symm Y from fun _ => rfl]
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.inf_iff_and, Setoid.comap_rel]
    rw [← w225091.w381547 hY (w365556 ω) (w365556 ω'), hoff, and_assoc, w313408]
  · have hY : v973332.w662836 (x t) I := hx.pos t (not_le.1 ht)
    simp only [w142571.v003468, w142571.move, if_neg ht]
    rw [show ∀ Y : v973332 v642603, v973332.move s Y = Setoid.comap s.symm Y from fun _ => rfl]
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.comap_rel]
    exact (w225091.w381547 hY (w365556 ω) (w365556 ω')).symm

theorem w072868 {I S₀ S₁ : Finset v642603} {σ' : Equiv.Perm v642603} {s' : Equiv.Perm (v257026 v642603)}
    (hs : ∀ (ω : v257026 v642603) (n : v642603), (s ω (σ n) : ℕ) = ω n)
    (hs' : ∀ (ω : v257026 v642603) (n : v642603), (s' ω (σ' n) : ℕ) = ω n) (hI : ∀ n ∈ I, σ' n = σ n)
    (w209012 : ∀ n ∉ S₀, σ n = n) (hS₁ : ∀ n ∉ S₁, σ' n = n) : Renaming (s⁻¹ * s') ((S₀ ∪ S₁) \ I) := by
  have w107972 : ∀ (ω : v257026 v642603) (n : v642603), (((s⁻¹ * s') ω) n : ℕ) = ω (σ'.symm (σ n)) := fun ω n =>
    (w907657 hs (s' ω) n).trans (v161983 hs' ω (σ n))
  have hπ : ∀ n ∉ (S₀ ∪ S₁) \ I, σ'.symm (σ n) = n := by
    intro n hn
    by_cases hnI : n ∈ I
    · rw [← hI n hnI, Equiv.symm_apply_apply]
    · have hn' : n ∉ S₀ ∪ S₁ := fun h => hn (Finset.mem_sdiff.2 ⟨h, hnI⟩)
      rw [w209012 n (fun h => hn' (Finset.mem_union_left _ h)), Equiv.symm_apply_eq,
        hS₁ n (fun h => hn' (Finset.mem_union_right _ h))]
  have hinj : Function.Injective fun n => σ'.symm (σ n) := fun a b h => σ.injective (σ'.symm.injective h)
  refine ⟨fun ω => w741378.2 fun n hn => Fin.ext ((w107972 ω n).trans (w225091.w282254 ω (hπ n hn))),
    fun ω ω' h => w947243.2 fun n hn => ?_⟩
  have w513829 : σ'.symm (σ n) ∈ (S₀ ∪ S₁) \ I := by
    by_contra hc
    have e : σ'.symm (σ n) = n := hinj (hπ _ hc)
    rw [e] at hc
    exact hc hn
  exact Fin.ext ((w107972 ω n).trans ((congrArg Fin.val (w947243.1 h _ w513829)).trans (w107972 ω' n).symm))

theorem w959297 {I' : Finset v642603} {g : Equiv.Perm (v257026 v642603)}
    (hs : ∀ (ω : v257026 v642603) (n : v642603), (s ω (σ n) : ℕ) = ω n) (hg : Renaming g I') :
    Renaming (s⁻¹ * g * s) (I'.image σ.symm) := by
  have w107972 : ∀ (ω : v257026 v642603) (n : v642603), (((s⁻¹ * g * s) ω) n : ℕ) = g (s ω) (σ n) := fun ω n =>
    w907657 hs (g (s ω)) n
  refine ⟨fun ω => w741378.2 fun n hn => Fin.ext ?_, fun ω ω' h => w947243.2 fun n hn => Fin.ext ?_⟩
  · have w203449 : σ n ∉ I' := fun h => hn (Finset.mem_image.2 ⟨σ n, h, σ.symm_apply_apply n⟩)
    rw [w107972, w741378.1 (hg.1 (s ω)) _ w203449, hs]
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    have w827117 : w253013 I' (s ω) (s ω') := w947243.2 fun k hk => Fin.ext (by
      rw [v161983 hs, v161983 hs]
      exact congrArg Fin.val (w947243.1 h _ (Finset.mem_image_of_mem _ hk)))
    rw [w107972, w107972, σ.apply_symm_apply, w947243.1 (hg.2 _ _ w827117) m hm]

end w673210

theorem w290311 {R : Type} [CommRing R] {M : v747052.{u} R} {𝒰 𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ 𝒱)
    {ι : Type} [Fintype ι] {S : M.Sub ι} (hS : v747052.v968609 𝒰 ι S) : v747052.v968609 𝒱 ι S := by
  induction hS with
  | gen hU => exact v747052.v968609.gen (h hU)
  | bot ι => exact v747052.v968609.bot ι
  | inf _ _ w615803 w941401 => exact v747052.v968609.inf w615803 w941401
  | sup _ _ w615803 w941401 => exact v747052.v968609.sup w615803 w941401
  | map t _ ih => exact v747052.v968609.map t ih
  | comap t _ ih => exact v747052.v968609.comap t ih

theorem w468103 (I : Finset v642603) : ∃ (σ : Equiv.Perm v642603) (s : w354531 v642603) (S : Finset v642603),
    (∀ (ω : v257026 v642603) (n : v642603), (s.1 ω (σ n) : ℕ) = ω n) ∧ (∀ n ∈ I, σ n = v642603.v602423 0 n) ∧
      ∀ n ∉ S, σ n = n := by
  obtain ⟨σ, S, hl, hI, hS⟩ := w225091.w192523 I (v642603.v602423 0)
    (fun a _ b _ h => (v642603.w613597 h).2) (fun n _ => rfl)
  have hσ : ∀ n, w855532.size (σ n) = w855532.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [hl n]
  exact ⟨σ, ⟨w225091.w534083 σ hσ, (⟨S, w225091.w345822 hσ hS⟩ : w663204 (w225091.w534083 σ hσ))⟩, S,
    w225091.w782639 hσ, hI, hS⟩

end w920300.w196431.w578569
