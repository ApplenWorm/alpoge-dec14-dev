import P.M62711
set_option autoImplicit false

theorem w249175.P.w102136 : w249175.w108477 := by
  intro T _ U Z S n fd hn hE hW
  let Y : ℕ → Set T := fun k => {a | ∀ w ∈ w249175.w689164 S k, a + w ∈ Z}
  have w097175 : ∀ k k', k ≤ k' → w249175.w689164 S k ⊆ w249175.w689164 S k' := fun k k' h a ⟨l, h1, h2⟩ => ⟨l, h1.trans h, h2⟩
  let V : ℕ → Submodule w249175.Q U := fun k => ⨅ a ∈ Y k, LinearMap.ker ((LinearMap.proj a : (T → w249175.Q) →ₗ[w249175.Q] w249175.Q) ∘ₗ U.subtype)
  have w575652 : ∀ k f, f ∈ V k ↔ ∀ a ∈ Y k, f.1 a = 0 := fun k f => by
    simp only [V, Submodule.mem_iInf, LinearMap.mem_ker]
    exact Iff.rfl
  obtain ⟨k, hk, e⟩ : ∃ k ≤ n, Y k ⊆ Y (k + 1) := by
    by_contra hc
    have w779923 : ∀ k ≤ n + 1, k ≤ Module.finrank w249175.Q (V k) := fun k hk => by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have lt : V k < V (k + 1) := lt_of_le_not_ge (fun f hf => (w575652 _ _).2 fun a ha => (w575652 _ _).1 hf a fun w hw => ha w (w097175 _ _ (Nat.le_succ k) hw)) fun ge => hc ⟨k, by omega, fun a ha w hw => by
          obtain ⟨E, w110935, hE⟩ := hE w
          exact (hE a).2 fun f hf => (w575652 _ _).1 (ge ((w575652 _ ⟨f, w110935 hf⟩).2 fun a' ha' => (hE a').1 (ha' w hw) f hf)) a ha⟩
        have := Submodule.finrank_lt_finrank_of_lt lt
        have := ih (by omega)
        omega
    have := (w779923 (n + 1) le_rfl).trans (Submodule.finrank_le _)
    omega
  have st : ∀ s, s ∈ S ∨ -s ∈ S → ∀ a ∈ Y k, a + s ∈ Y k := fun s hs a ha w ⟨l, h1, h2, h3⟩ => by
    rw [add_assoc]
    exact e ha _ ⟨s :: l, Nat.succ_le_succ h1, List.forall_mem_cons.2 ⟨hs, h2⟩, by rw [List.sum_cons, h3]⟩
  intro x hx
  have al : ∀ a ∈ Y k, a + x ∈ Y k ∧ a - x ∈ Y k := by
    refine AddSubgroup.closure_induction (p := fun x _ => ∀ a ∈ Y k, a + x ∈ Y k ∧ a - x ∈ Y k) (fun s hs a ha => ⟨st s (.inl hs) a ha, ?_⟩) (fun a ha => ?_) (fun x y _ _ hx hy a ha => ?_) (fun x _ hx a ha => ?_) hx
    · rw [sub_eq_add_neg]
      exact st _ (.inr (by rwa [neg_neg])) a ha
    · rw [add_zero, sub_zero]
      exact ⟨ha, ha⟩
    · rw [← add_assoc, ← sub_sub]
      exact ⟨(hy _ (hx a ha).1).1, (hy _ (hx a ha).2).2⟩
    · rw [sub_neg_eq_add, ← sub_eq_add_neg]
      exact (hx a ha).symm
  have := (al 0 fun w hw => by rw [zero_add]; exact hW (w097175 _ _ hk hw)).1 0 ⟨[], Nat.zero_le _, by simp, rfl⟩
  rwa [zero_add, add_zero] at this
