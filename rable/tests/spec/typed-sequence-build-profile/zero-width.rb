
#[verified] fn main()->u8 effects [Alloc] ensures{result==91}
{
 let values:Vec<[u8;0]>=vec_empty::<[u8;0]>();
 vec_drop(values);return 91;
}
