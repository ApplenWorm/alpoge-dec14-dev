import P.M86899
import P.M79042

set_option autoImplicit false
namespace w258468.w301416

theorem w499272 : w258468.w764964 := fun _ _ _ _ _ _ _ _ => ⟨fun _ => w403806, fun _ i => ⟨fun _ h p => le_antisymm
  (fun _ a => Ideal.mem_span_singleton.2 (gen i p h a)) ((Ideal.span_singleton_le_iff_mem _).2 h),
    fun n => ((RingHom.ker_isPrime _).exists_mem_prime_of_ne_bot n).imp fun _ q => ⟨q.1, q.2.irreducible⟩⟩⟩

end w258468.w301416
