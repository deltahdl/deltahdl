#pragma once

#include "simulator/vpi_user.h"

extern "C" {

PLI_INT32 vpi_compare_objects_1364v1995(vpiHandle obj1, vpiHandle obj2);
PLI_INT32 vpi_get_1364v1995(PLI_INT32 property, vpiHandle obj);
PLI_BYTE8* vpi_get_str_1364v1995(PLI_INT32 property, vpiHandle obj);
void vpi_get_value_1364v1995(vpiHandle obj, s_vpi_value* value);
vpiHandle vpi_handle_1364v1995(PLI_INT32 type, vpiHandle ref);
vpiHandle vpi_handle_by_index_1364v1995(vpiHandle parent, PLI_INT32 index);
vpiHandle vpi_handle_by_multi_index_1364v1995(vpiHandle parent,
                                              PLI_INT32 num_index,
                                              PLI_INT32* index_array);
vpiHandle vpi_handle_by_name_1364v1995(PLI_BYTE8* name, vpiHandle scope);
vpiHandle vpi_handle_multi_1364v1995(PLI_INT32 type, vpiHandle ref1,
                                     vpiHandle ref2);
vpiHandle vpi_put_value_1364v1995(vpiHandle obj, s_vpi_value* value,
                                  s_vpi_time* time, PLI_INT32 flags);
vpiHandle vpi_register_cb_1364v1995(s_cb_data* data);
vpiHandle vpi_scan_1364v1995(vpiHandle iterator);
PLI_INT32 vpi_control_1364v1995(PLI_INT32 operation, ...);
vpiHandle vpi_iterate_1364v1995(PLI_INT32 type, vpiHandle ref);

PLI_INT32 vpi_compare_objects_1364v2001(vpiHandle obj1, vpiHandle obj2);
PLI_INT32 vpi_get_1364v2001(PLI_INT32 property, vpiHandle obj);
PLI_BYTE8* vpi_get_str_1364v2001(PLI_INT32 property, vpiHandle obj);
void vpi_get_value_1364v2001(vpiHandle obj, s_vpi_value* value);
vpiHandle vpi_handle_1364v2001(PLI_INT32 type, vpiHandle ref);
vpiHandle vpi_handle_by_index_1364v2001(vpiHandle parent, PLI_INT32 index);
vpiHandle vpi_handle_by_multi_index_1364v2001(vpiHandle parent,
                                              PLI_INT32 num_index,
                                              PLI_INT32* index_array);
vpiHandle vpi_handle_by_name_1364v2001(PLI_BYTE8* name, vpiHandle scope);
vpiHandle vpi_handle_multi_1364v2001(PLI_INT32 type, vpiHandle ref1,
                                     vpiHandle ref2);
vpiHandle vpi_put_value_1364v2001(vpiHandle obj, s_vpi_value* value,
                                  s_vpi_time* time, PLI_INT32 flags);
vpiHandle vpi_register_cb_1364v2001(s_cb_data* data);
vpiHandle vpi_scan_1364v2001(vpiHandle iterator);
PLI_INT32 vpi_control_1364v2001(PLI_INT32 operation, ...);
vpiHandle vpi_iterate_1364v2001(PLI_INT32 type, vpiHandle ref);

PLI_INT32 vpi_compare_objects_1364v2005(vpiHandle obj1, vpiHandle obj2);
PLI_INT32 vpi_get_1364v2005(PLI_INT32 property, vpiHandle obj);
PLI_BYTE8* vpi_get_str_1364v2005(PLI_INT32 property, vpiHandle obj);
void vpi_get_value_1364v2005(vpiHandle obj, s_vpi_value* value);
vpiHandle vpi_handle_1364v2005(PLI_INT32 type, vpiHandle ref);
vpiHandle vpi_handle_by_index_1364v2005(vpiHandle parent, PLI_INT32 index);
vpiHandle vpi_handle_by_multi_index_1364v2005(vpiHandle parent,
                                              PLI_INT32 num_index,
                                              PLI_INT32* index_array);
vpiHandle vpi_handle_by_name_1364v2005(PLI_BYTE8* name, vpiHandle scope);
vpiHandle vpi_handle_multi_1364v2005(PLI_INT32 type, vpiHandle ref1,
                                     vpiHandle ref2);
vpiHandle vpi_put_value_1364v2005(vpiHandle obj, s_vpi_value* value,
                                  s_vpi_time* time, PLI_INT32 flags);
vpiHandle vpi_register_cb_1364v2005(s_cb_data* data);
vpiHandle vpi_scan_1364v2005(vpiHandle iterator);
PLI_INT32 vpi_control_1364v2005(PLI_INT32 operation, ...);
vpiHandle vpi_iterate_1364v2005(PLI_INT32 type, vpiHandle ref);

PLI_INT32 vpi_compare_objects_1800v2005(vpiHandle obj1, vpiHandle obj2);
PLI_INT32 vpi_get_1800v2005(PLI_INT32 property, vpiHandle obj);
PLI_BYTE8* vpi_get_str_1800v2005(PLI_INT32 property, vpiHandle obj);
void vpi_get_value_1800v2005(vpiHandle obj, s_vpi_value* value);
vpiHandle vpi_handle_1800v2005(PLI_INT32 type, vpiHandle ref);
vpiHandle vpi_handle_by_index_1800v2005(vpiHandle parent, PLI_INT32 index);
vpiHandle vpi_handle_by_multi_index_1800v2005(vpiHandle parent,
                                              PLI_INT32 num_index,
                                              PLI_INT32* index_array);
vpiHandle vpi_handle_by_name_1800v2005(PLI_BYTE8* name, vpiHandle scope);
vpiHandle vpi_handle_multi_1800v2005(PLI_INT32 type, vpiHandle ref1,
                                     vpiHandle ref2);
vpiHandle vpi_put_value_1800v2005(vpiHandle obj, s_vpi_value* value,
                                  s_vpi_time* time, PLI_INT32 flags);
vpiHandle vpi_register_cb_1800v2005(s_cb_data* data);
vpiHandle vpi_scan_1800v2005(vpiHandle iterator);
PLI_INT32 vpi_control_1800v2005(PLI_INT32 operation, ...);
vpiHandle vpi_iterate_1800v2005(PLI_INT32 type, vpiHandle ref);

PLI_INT32 vpi_compare_objects_1800v2009(vpiHandle obj1, vpiHandle obj2);
PLI_INT32 vpi_get_1800v2009(PLI_INT32 property, vpiHandle obj);
PLI_BYTE8* vpi_get_str_1800v2009(PLI_INT32 property, vpiHandle obj);
void vpi_get_value_1800v2009(vpiHandle obj, s_vpi_value* value);
vpiHandle vpi_handle_1800v2009(PLI_INT32 type, vpiHandle ref);
vpiHandle vpi_handle_by_index_1800v2009(vpiHandle parent, PLI_INT32 index);
vpiHandle vpi_handle_by_multi_index_1800v2009(vpiHandle parent,
                                              PLI_INT32 num_index,
                                              PLI_INT32* index_array);
vpiHandle vpi_handle_by_name_1800v2009(PLI_BYTE8* name, vpiHandle scope);
vpiHandle vpi_handle_multi_1800v2009(PLI_INT32 type, vpiHandle ref1,
                                     vpiHandle ref2);
vpiHandle vpi_put_value_1800v2009(vpiHandle obj, s_vpi_value* value,
                                  s_vpi_time* time, PLI_INT32 flags);
vpiHandle vpi_register_cb_1800v2009(s_cb_data* data);
vpiHandle vpi_scan_1800v2009(vpiHandle iterator);
PLI_INT32 vpi_control_1800v2009(PLI_INT32 operation, ...);
vpiHandle vpi_iterate_1800v2009(PLI_INT32 type, vpiHandle ref);

PLI_INT32 vpi_compare_objects_1800v2012(vpiHandle obj1, vpiHandle obj2);
PLI_INT32 vpi_get_1800v2012(PLI_INT32 property, vpiHandle obj);
PLI_BYTE8* vpi_get_str_1800v2012(PLI_INT32 property, vpiHandle obj);
void vpi_get_value_1800v2012(vpiHandle obj, s_vpi_value* value);
vpiHandle vpi_handle_1800v2012(PLI_INT32 type, vpiHandle ref);
vpiHandle vpi_handle_by_index_1800v2012(vpiHandle parent, PLI_INT32 index);
vpiHandle vpi_handle_by_multi_index_1800v2012(vpiHandle parent,
                                              PLI_INT32 num_index,
                                              PLI_INT32* index_array);
vpiHandle vpi_handle_by_name_1800v2012(PLI_BYTE8* name, vpiHandle scope);
vpiHandle vpi_handle_multi_1800v2012(PLI_INT32 type, vpiHandle ref1,
                                     vpiHandle ref2);
vpiHandle vpi_put_value_1800v2012(vpiHandle obj, s_vpi_value* value,
                                  s_vpi_time* time, PLI_INT32 flags);
vpiHandle vpi_register_cb_1800v2012(s_cb_data* data);
vpiHandle vpi_scan_1800v2012(vpiHandle iterator);
PLI_INT32 vpi_control_1800v2012(PLI_INT32 operation, ...);
vpiHandle vpi_iterate_1800v2012(PLI_INT32 type, vpiHandle ref);
}
